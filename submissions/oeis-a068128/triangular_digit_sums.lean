import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Triangular numbers with prescribed decimal digit sum

For every m ≥ 2 there are arbitrarily large triangular numbers with digit
sum m(m+1)/2. The proof uses ordinary base-ten digits from Mathlib.
The full classification covers every nonnegative target digit sum.

To check this file, use Lean 4.33.1 and a Mathlib checkout at
0df444a360eaa60ab8c11dca51a86af692955474. From that checkout run
`lake env lean /absolute/path/to/triangular_digit_sums.lean`.
-/

namespace TriangularDigitSums

def triangle (n : ℕ) : ℕ := n * (n + 1) / 2

def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

private theorem double_triangle (n : ℕ) : 2 * triangle n = n * (n + 1) := by
  simpa [triangle, Nat.mul_comm 2] using Nat.div_mul_cancel (Nat.two_dvd_mul_add_one n)

private theorem digitSum_blocks {k lo hi : ℕ} (hlo : lo < 10 ^ k) :
    digitSum (lo + 10 ^ k * hi) = digitSum lo + digitSum hi := by
  by_cases h : hi = 0
  · simp [h, digitSum]
  have hlen := (Nat.digits_length_le_iff (b := 10) (by decide) lo).2 hlo
  have heq := Nat.digits_append_zeroes_append_digits (b := 10) (n := lo)
    (m := hi) (k := k - (Nat.digits 10 lo).length) (by decide) (by omega)
  rw [show (Nat.digits 10 lo).length + (k - (Nat.digits 10 lo).length) = k by omega] at heq
  simp [digitSum, ← heq]

private theorem triangle_shift (x q : ℕ) :
    triangle (x + 2*q) = triangle x + q * ((2*x+1) + q*2) := by
  have h := double_triangle (x + 2*q)
  have hx := double_triangle x
  nlinarith only [h, hx]

private theorem extend (x m B : ℕ)
    (ht : digitSum (triangle x) = triangle m)
    (hl : digitSum (2*x+1) = 2*m+1) :
    ∃ y, B < triangle y ∧ digitSum (triangle y) = triangle (m+2) ∧
      digitSum (2*y+1) = 2*(m+2)+1 := by
  let k := B + triangle x + (2*x+1) + 1
  let q := 10 ^ k
  have hk : k < q := Nat.lt_pow_self (by decide : 1 < 10)
  have htq : triangle x < 10 ^ k := by dsimp [q, k] at hk; dsimp [k]; omega
  have hlq : 2*x+1 < 10 ^ k := by dsimp [q, k] at hk; dsimp [k]; omega
  have hbq : B < q := by dsimp [k] at hk; omega
  refine ⟨x+2*q, ?_, ?_, ?_⟩
  · rw [triangle_shift]
    nlinarith only [hbq, Nat.zero_le (triangle x), Nat.zero_le (q*x),
      Nat.zero_le (q*q)]
  · rw [triangle_shift, digitSum_blocks htq, digitSum_blocks hlq, ht, hl]
    have hsmall : digitSum 2 = 2 := by decide
    rw [hsmall]
    nlinarith only [double_triangle m, double_triangle (m+2)]
  · rw [show 2*(x+2*q)+1 = (2*x+1) + 10^k*4 by dsimp [q]; ring,
      digitSum_blocks hlq, hl]
    have hsmall : digitSum 4 = 4 := by decide
    omega

private theorem representative (m : ℕ) :
    ∃ x, digitSum (triangle x) = triangle m ∧ digitSum (2*x+1) = 2*m+1 := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨0, by decide, by decide⟩
  | one => exact ⟨1, by decide, by decide⟩
  | more m hm _ =>
    obtain ⟨x, ht, hl⟩ := hm
    obtain ⟨y, _, hyt, hyl⟩ := extend x m 0 ht hl
    exact ⟨y, hyt, hyl⟩

/-- The triangular numbers of each prescribed triangular digit sum from three onward
are unbounded in value. -/
theorem unbounded (m : ℕ) (hm : 2 ≤ m) (B : ℕ) :
    ∃ n, B < triangle n ∧ digitSum (triangle n) = triangle m := by
  obtain ⟨x, ht, hl⟩ := representative (m-2)
  obtain ⟨y, hB, hyt, _⟩ := extend x (m-2) B ht hl
  exact ⟨y, hB, by simpa [Nat.sub_add_cancel hm] using hyt⟩

private theorem digitSum_step (n : ℕ) :
    digitSum n = n % 10 + digitSum (n / 10) := by
  by_cases hn : n = 0
  · simp [hn, digitSum]
  · simp [digitSum, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]

private theorem eq_zero_of_digitSum_zero (n : ℕ) (h : digitSum n = 0) : n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hn
    have hs := digitSum_step n
    have hz := ih (n/10) (Nat.div_lt_self (by omega) (by decide)) (by omega)
    omega

private theorem power_ten_of_digitSum_one (n : ℕ) (h : digitSum n = 1) :
    ∃ k : ℕ, n = 10 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hs := digitSum_step n
    by_cases hz : digitSum (n / 10) = 0
    · have := eq_zero_of_digitSum_zero _ hz
      exact ⟨0, by simp; omega⟩
    · have hn : n ≠ 0 := by rintro rfl; contradiction
      obtain ⟨k, hk⟩ := ih (n/10) (Nat.div_lt_self (by omega) (by decide)) (by omega)
      exact ⟨k+1, by rw [pow_succ, ← hk]; omega⟩

private theorem five_grows (k : ℕ) : 2 ^ (k+3) + 1 < 5 ^ (k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+3 = (k+3)+1 by omega, show k+1+2 = (k+2)+1 by omega,
      pow_succ (2 : ℕ) (k+3), pow_succ (5 : ℕ) (k+2)]
    omega

/-- The only triangular values whose decimal digit sum is one. -/
theorem digitSum_one (n : ℕ) (h : digitSum (triangle n) = 1) :
    triangle n = 1 ∨ triangle n = 10 := by
  obtain ⟨k, hk⟩ := power_ten_of_digitSum_one _ h
  rcases k with _ | k
  · exact Or.inl hk
  rcases k with _ | k
  · exact Or.inr hk
  let p := 5 ^ (k+2)
  let b := 2 ^ (k+3)
  have hp : 0 < p := by dsimp [p]; positivity
  have hb : b+1 < p := five_grows k
  have hprod : n * (n+1) = p*b := by
    rw [← double_triangle, hk]
    change 2 * (2*5)^(k+2) = 5^(k+2) * 2^(k+3)
    rw [mul_pow, pow_succ (2 : ℕ) (k+2)]
    ring
  have hd : p ∣ n*(n+1) := by rw [hprod]; exact dvd_mul_right _ _
  have h5 : Nat.Prime 5 := by decide
  have hdiv : p ∣ n ∨ p ∣ n+1 := by
    by_cases h5n : 5 ∣ n
    · left
      have hcop : Nat.Coprime 5 (n+1) := h5.coprime_iff_not_dvd.mpr (by omega)
      exact (hcop.pow_left (k+2)).dvd_of_dvd_mul_right hd
    · right
      have hcop : Nat.Coprime 5 n := h5.coprime_iff_not_dvd.mpr h5n
      exact (hcop.pow_left (k+2)).dvd_of_dvd_mul_left hd
  have hn : 0 < n := by
    by_contra! he; have : n = 0 := by omega
    simp [this, triangle, digitSum] at h
  have hpn : p ≤ n+1 := hdiv.elim
    (fun d => (Nat.le_of_dvd hn d).trans (by omega)) (Nat.le_of_dvd (by omega))
  have hlt : b*p < n*(n+1) :=
    Nat.mul_lt_mul_of_lt_of_le (by omega) hpn (by omega)
  rw [hprod, Nat.mul_comm b p] at hlt
  exact (Nat.lt_irrefl _ hlt).elim

private theorem digitSum_small (n : ℕ) (h : n < 10) : digitSum n = n := by
  rw [digitSum_step, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
  simp [digitSum]

private theorem digitSum_complement {k n : ℕ} (hn : n < 10^k) :
    digitSum (10^k-1-n) + digitSum n = 9*k := by
  induction k generalizing n with
  | zero =>
    simp at hn; subst n; decide
  | succ k ih =>
    rw [pow_succ] at hn ⊢
    have hy : n / 10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr hn
    have hr : n % 10 < 10 := Nat.mod_lt _ (by decide)
    have hv : 10^k*10-1-n = (9-n%10) + 10^1*(10^k-1-n/10) := by omega
    rw [hv, digitSum_blocks (k := 1) (by omega), digitSum_small (9-n%10) (by omega)]
    have hd := digitSum_step n
    have hc := ih hy
    omega

def OccursUnboundedly (d : ℕ) : Prop :=
  ∀ B : ℕ, ∃ n, B < triangle n ∧ digitSum (triangle n) = d

private theorem family (u e : ℕ) (hu : 0 < u) :
    OccursUnboundedly (digitSum (2*u^2) + digitSum ((2*e+1)*u) + digitSum (triangle e)) := by
  intro B
  let k := B + triangle e + (2*e+1)*u + 1
  let q := 10^k
  have hk : k < q := Nat.lt_pow_self (by decide : 1 < 10)
  have hlow : triangle e < 10^k := by dsimp [q,k] at hk; dsimp [k]; omega
  have hmid : (2*e+1)*u < 10^k := by dsimp [q,k] at hk; dsimp [k]; omega
  have hb : B < q := by dsimp [k] at hk; omega
  have hpos : 0 < q := by omega
  have hbase : triangle (e+2*(u*q)) =
      triangle e + q * ((2*e+1)*u + q*(2*u^2)) := by rw [triangle_shift]; ring
  refine ⟨e+2*(u*q), ?_, ?_⟩
  · rw [hbase]
    have hcoef : 0 < (2*e+1)*u + q*(2*u^2) := by positivity
    have := Nat.le_mul_of_pos_right q hcoef
    omega
  · rw [hbase, digitSum_blocks hlow, digitSum_blocks hmid]
    omega

private theorem template (c r e k : ℕ) (hc : 0 < c) (hr : 0 < r)
    (hV : 4*c*r ≤ 10^k) (hC : 2*r^2 < 10^k) (hG : (2*e+1)*r ≤ 10^k) :
    let u := c*10^k-r
    digitSum (2*u^2) + digitSum ((2*e+1)*u) + digitSum (triangle e) +
      digitSum (4*c*r-1) + digitSum ((2*e+1)*r-1) =
    18*k + digitSum (2*c^2-1) + digitSum (2*r^2) + digitSum ((2*e+1)*c-1) +
      digitSum (triangle e) := by
  let q := 10^k
  have hq : 0 < q := by positivity
  have hrq : r ≤ c*q :=
    (Nat.le_mul_of_pos_left r (by positivity : 0 < 4*c)).trans
      (hV.trans (Nat.le_mul_of_pos_left q hc))
  have hA : 1 ≤ 2*c^2 := Nat.succ_le_of_lt (by positivity)
  have hD : 1 ≤ (2*e+1)*c := Nat.succ_le_of_lt (by positivity)
  have hVp : 0 < 4*c*r := by positivity
  have hGp : 0 < (2*e+1)*r := by positivity
  have hLo : q-4*c*r < 10^k := by dsimp [q]; omega
  have hLo' : q-(2*e+1)*r < 10^k := by dsimp [q]; omega
  have hsq : 2*(c*q-r)^2 = 2*r^2 + q*((q-4*c*r)+q*(2*c^2-1)) := by
    have hV' : 4*c*r ≤ q := hV
    zify [hrq,hV',hA]
    ring
  have hlin : (2*e+1)*(c*q-r) = (q-(2*e+1)*r) + q*((2*e+1)*c-1) := by
    have hG' : (2*e+1)*r ≤ q := hG
    zify [hrq,hG',hD]
    ring
  dsimp only
  change digitSum (2*(c*q-r)^2) + digitSum ((2*e+1)*(c*q-r)) + _ + _ + _ = _
  rw [hsq, hlin, digitSum_blocks hC, digitSum_blocks hLo, digitSum_blocks hLo']
  have hv := digitSum_complement (k := k) (n := 4*c*r-1) (by omega)
  have hg := digitSum_complement (k := k) (n := (2*e+1)*r-1) (by omega)
  rw [show 10^k-1-(4*c*r-1) = q-4*c*r by dsimp [q]; omega] at hv
  rw [show 10^k-1-((2*e+1)*r-1) = q-(2*e+1)*r by dsimp [q]; omega] at hg
  omega

private def validRow (c r e k d : ℕ) : Prop :=
  0 < c ∧ 0 < r ∧ r < c*10^k ∧ 4*c*r ≤ 10^k ∧
  2*r^2 < 10^k ∧ (2*e+1)*r ≤ 10^k ∧
  d + digitSum (4*c*r-1) + digitSum ((2*e+1)*r-1) =
    18*k + digitSum (2*c^2-1) + digitSum (2*r^2) +
      digitSum ((2*e+1)*c-1) + digitSum (triangle e)

private instance (c r e k d : ℕ) : Decidable (validRow c r e k d) := by
  unfold validRow
  infer_instance

private theorem fromRow (c r e k d target : ℕ) (h : validRow c r e k d)
    (hle : d ≤ target) (hmod : target % 18 = d % 18) : OccursUnboundedly target := by
  obtain ⟨hc,hr,hu,hV,hC,hG,hbase⟩ := h
  let j := (target-d)/18
  have htarget : target = d+18*j := by dsimp [j]; omega
  have hq : 10^k ≤ (10:ℕ)^(k+j) := Nat.pow_le_pow_right (by decide) (by omega)
  let u := c*10^(k+j)-r
  have hpos : 0 < u := by
    have hle' := Nat.mul_le_mul_left c hq
    dsimp [u]; omega
  have hds := template c r e (k+j) hc hr (hV.trans hq) (hC.trans_le hq) (hG.trans hq)
  change digitSum (2*u^2) + digitSum ((2*e+1)*u) + _ + _ + _ = _ at hds
  have hd : digitSum (2*u^2) + digitSum ((2*e+1)*u) + digitSum (triangle e) = target := by omega
  exact hd ▸ family u e hpos

private theorem fromSeed (u e d : ℕ) (hu : 0 < u)
    (hd : digitSum (2*u^2) + digitSum ((2*e+1)*u) + digitSum (triangle e) = d) :
    OccursUnboundedly d := hd ▸ family u e hu

def AdmissibleResidue (d : ℕ) : Prop :=
  d%9 = 0 ∨ d%9 = 1 ∨ d%9 = 3 ∨ d%9 = 6

/-- Every admissible digit sum greater than one occurs at arbitrarily large
triangular numbers, including digit sums that are not themselves triangular. -/
theorem all_admissible (d : ℕ) (hd : 2 ≤ d) (hr : AdmissibleResidue d) :
    OccursUnboundedly d := by
  unfold AdmissibleResidue at hr
  by_cases hsmall : d < 18
  · have : d=3 ∨ d=6 ∨ d=9 ∨ d=10 ∨ d=12 ∨ d=15 := by omega
    rcases this with h | h | h | h | h | h <;> subst d
    · exact fromSeed 1 0 3 (by decide) (by decide)
    · exact fromSeed 1 1 6 (by decide) (by decide)
    · exact fromSeed 4 0 9 (by decide) (by decide)
    · exact fromSeed 2 0 10 (by decide) (by decide)
    · exact fromSeed 3 0 12 (by decide) (by decide)
    · exact fromSeed 2 1 15 (by decide) (by decide)
  · have : d%18=0 ∨ d%18=1 ∨ d%18=3 ∨ d%18=6 ∨
        d%18=9 ∨ d%18=10 ∨ d%18=12 ∨ d%18=15 := by omega
    rcases this with h | h | h | h | h | h | h | h
    · exact fromRow 1 1 0 1 18 d (by decide) (by omega) (by omega)
    · exact fromRow 1 1 1 1 19 d (by decide) (by omega) (by omega)
    · exact fromRow 2 1 0 1 21 d (by decide) (by omega) (by omega)
    · exact fromRow 2 1 1 1 24 d (by decide) (by omega) (by omega)
    · exact fromRow 4 5 1 2 27 d (by decide) (by omega) (by omega)
    · exact fromRow 2 1 2 1 28 d (by decide) (by omega) (by omega)
    · exact fromRow 1 5 1 2 30 d (by decide) (by omega) (by omega)
    · exact fromRow 1 4 0 2 33 d (by decide) (by omega) (by omega)

private theorem residues (n : ℕ) : AdmissibleResidue (digitSum (triangle n)) := by
  let d := digitSum (triangle n)
  have hsum : triangle n ≡ d [MOD 9] := Nat.modEq_digits_sum 9 10 (by decide) _
  have hn := Nat.mod_modEq n 9
  have hdt := (Nat.mod_modEq d 9).trans hsum.symm
  have hmul : 2*(d%9) ≡ (n%9)*(n%9+1) [MOD 9] := by
    calc
      _ ≡ 2*triangle n [MOD 9] := hdt.mul_left 2
      _ = n*(n+1) := double_triangle n
      _ ≡ _ [MOD 9] := (hn.mul (hn.add_right 1)).symm
  have table : ∀ a r : Fin 9, (2*r.val)%9 = (a.val*(a.val+1))%9 →
      r.val=0 ∨ r.val=1 ∨ r.val=3 ∨ r.val=6 := by decide
  exact table ⟨n%9, Nat.mod_lt _ (by decide)⟩ ⟨d%9, Nat.mod_lt _ (by decide)⟩ hmul

/-- Complete classification by size and residue modulo nine. -/
theorem classification (d : ℕ) : OccursUnboundedly d ↔ 2 ≤ d ∧ AdmissibleResidue d := by
  constructor
  · intro h
    obtain ⟨n, hn, hs⟩ := h 10
    have htwo : 2 ≤ d := by
      by_contra! hlow
      rcases (show d=0 ∨ d=1 by omega) with h0 | h1
      · have := eq_zero_of_digitSum_zero _ (hs.trans h0)
        omega
      · have := digitSum_one n (hs.trans h1)
        omega
    exact ⟨htwo, hs ▸ residues n⟩
  · rintro ⟨hd,hr⟩
    exact all_admissible d hd hr

/-- The original triangular-target assertion holds exactly at indices ≥ 2. -/
theorem triangular_targets (m : ℕ) : OccursUnboundedly (triangle m) ↔ 2 ≤ m := by
  constructor
  · intro h
    have htwo := ((classification _).mp h).1
    by_contra! hl
    rcases (show m=0 ∨ m=1 by omega) with rfl | rfl <;> contradiction
  · exact unbounded m

theorem positive_universal_claim_is_false :
    ¬ (∀ m : ℕ, 0 < m → OccursUnboundedly (triangle m)) := by
  intro h
  have := (triangular_targets 1).mp (h 1 (by decide))
  omega

/-- The set-of-values formulation used by the catalogue, with both directions
and the exact boundary on its target index. -/
theorem infinite_triangular_values_iff (m : ℕ) :
    Set.Infinite {t : ℕ | (∃ n : ℕ, t = triangle n) ∧
      (Nat.digits 10 t).sum = triangle m} ↔ 2 ≤ m := by
  rw [← triangular_targets m, Set.infinite_iff_exists_gt]
  constructor
  · intro h B
    obtain ⟨t, ⟨⟨n,rfl⟩,hs⟩,hlt⟩ := h B
    exact ⟨n,hlt,hs⟩
  · intro h B
    obtain ⟨n,hlt,hs⟩ := h B
    exact ⟨triangle n, ⟨⟨n,rfl⟩,hs⟩,hlt⟩

end TriangularDigitSums
