module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.MetricEquations
public import CriticalCollapse.Proofs.Ria279.F2Products

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull
open scoped Function

private theorem radial_gamma_jets {B : Set (ℝ × ℝ)} {g f : ℝ × ℝ → ℝ}
    (hB : UniqueDiffOn ℝ B) (hg : ContDiffOn ℝ 3 g B) (hf : ContDiffOn ℝ 3 f B)
    (e : EqOn (partialV B g) (fun q => g q*(q.2*(partialV B f q)^2)) B)
    {p : ℝ × ℝ} (hp : p ∈ B) :
    let a := partialV B f p
    let b := partialV B (partialV B f) p
    let d := partialV B (partialV B (partialV B f)) p
    let S := p.2*a^2
    let T := a^2+2*p.2*a*b
    let L := 4*a*b+2*p.2*(b^2+a*d)
    partialV B g p = g p*S ∧
    partialV B (partialV B g) p = g p*(T+S^2) ∧
    partialV B (partialV B (partialV B g)) p = g p*(L+3*S*T+S^3) := by
  intro a b d S T L
  let ρ : ℝ × ℝ → ℝ := Prod.snd
  let F := partialV B f
  let S₀ := fun q => ρ q*(F q)^2
  have hρ : ContDiffOn ℝ 2 ρ B := contDiff_snd.contDiffOn
  have hF : ContDiffOn ℝ 2 F B := contDiffOn_partialV hf hB
  have hS : ContDiffOn ℝ 2 S₀ B := hρ.mul (hF.pow 2)
  have er (q : ℝ × ℝ) (hq : q ∈ B) : partialV B ρ q = 1 :=
    partialV_eq_of_hasFDerivWithinAt
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).hasFDerivWithinAt (hB q hq)
  have er₂ : partialV B (partialV B ρ) p = 0 := by
    rw [partialV_congr er hp]
    exact partialV_eq_of_hasFDerivWithinAt (hasFDerivWithinAt_const (1:ℝ) p B) (hB p hp)
  have eSq (q : ℝ × ℝ) (hq : q ∈ B) :
      partialV B (fun z => (F z)^2) q = 2*F q*partialV B F q :=
    partialV_sq (hB q hq) (hF.differentiableOn (by norm_num) q hq)
  have eSq₂ : partialV B (partialV B (fun z => (F z)^2)) p =
      2*((partialV B F p)^2+F p*partialV B (partialV B F) p) := by
    rw [show (fun z => (F z)^2) = (fun z => F z*F z) by funext z; ring,
      Ria279.ribF2_secondProduct hB hF hF hp]
    ring
  have eS₁ : partialV B S₀ p = T := by
    rw [show S₀ = (fun q => ρ q*(F q)^2) from rfl,
      partialV_mul (f := ρ) (g := fun q => (F q)^2) (hB p hp)
        (hρ.differentiableOn (by norm_num) p hp)
        ((hF.differentiableOn (by norm_num) p hp).pow 2), er p hp, eSq p hp]
    dsimp [ρ,F,T,a,b]
    ring
  have eS₂ : partialV B (partialV B S₀) p = L := by
    rw [show S₀ = (fun q => ρ q*(F q)^2) from rfl,
      Ria279.ribF2_secondProduct hB hρ (hF.pow 2) hp, er p hp, er₂, eSq p hp, eSq₂]
    dsimp [ρ,F,L,a,b,d]
    ring
  have eg₂ (q : ℝ × ℝ) (hq : q ∈ B) :
      partialV B (partialV B g) q = g q*(partialV B S₀ q+(S₀ q)^2) := by
    have ee : EqOn (partialV B g) (fun q => g q*S₀ q) B := e
    rw [partialV_congr ee hq, partialV_mul (f := g) (g := S₀) (hB q hq)
      (hg.differentiableOn (by norm_num) q hq) (hS.differentiableOn (by norm_num) q hq), ee hq]
    ring
  refine ⟨e hp,(eg₂ p hp).trans (by rw [eS₁]),?_⟩
  have e' : EqOn (partialV B g) (fun q => g q*S₀ q) B := e
  have e'' : EqOn (partialV B (partialV B g))
      (partialV B (fun q => g q*S₀ q)) B := fun q hq => partialV_congr e' hq
  rw [partialV_congr e'' hp, Ria279.ribF2_secondProduct hB (hg.of_le (by norm_num)) hS hp,
    eg₂ p hp, e' hp, eS₁, eS₂]
  change g p*(T+S^2)*S + 2*(g p*S)*T + g p*L = _
  ring

/-- Radial metric weights on a Bondi image from scalar radial weights there.
The lapse transport uses first through third scalar derivatives. The
gammabar estimates then use only the mixed-radius equation. -/
theorem bondi_radial_metric_weights {B : Set (ℝ × ℝ)} {g h f : ℝ × ℝ → ℝ}
    {Λ K A : ℝ} (hK : 0 < K) (hA : 0 ≤ A)
    (hB : UniqueDiffOn ℝ B) (hg : ContDiffOn ℝ 3 g B) (hf : ContDiffOn ℝ 3 f B)
    (eg : EqOn (partialV B g) (fun q => g q*(q.2*(partialV B f q)^2)) B)
    (eh : EqOn (partialV B h) (fun q => -Λ*(g q*q.2)) B)
    {p : ℝ × ℝ} (hp : p ∈ B) {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ u)
    (hw : 0 ≤ w) (hr : 0 ≤ p.2) (hrU : p.2 ≤ A*u)
    (hg₀ : |g p| ≤ K*w)
    (hF : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      |((partialV B)^[k] f) p| ≤ K/(Real.sqrt u*Real.sqrt v*v^(k-1))) :
    let M := 1 + (4+4*A)*K^2
    let T := K*(M+3*M^2+M^3)
    let C := T + |Λ| * (K+2*T)*(1+A)
    ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      |((partialV B)^[k] g) p| ≤ C*w/v^k ∧
      |((partialV B)^[k] h) p| ≤ C*w*u/v^(k-1) := by
  intro M T C k hk₁ hk₃
  let W := Real.sqrt u*Real.sqrt v
  have hW : 0 < W := mul_pos (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv)
  have hW₂ : W^2 = u*v := by dsimp [W]; rw [mul_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
  let a := partialV B f p
  let b := partialV B (partialV B f) p
  let d := partialV B (partialV B (partialV B f)) p
  have ha : |a| ≤ K/W := by simpa [a,W] using hF 1 (by norm_num) (by norm_num)
  have hb : |b| ≤ K/(W*v) := by simpa [b,W,Function.iterate_succ_apply'] using hF 2 (by norm_num) (by norm_num)
  have hd : |d| ≤ K/(W*v^2) := by simpa [d,W,Function.iterate_succ_apply'] using hF 3 (by norm_num) (by norm_num)
  have hCM : 0 < M := by dsimp [M]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hTC : T ≤ C := le_add_of_nonneg_right (by positivity)
  have eA : A*K^2 ≤ M := by dsimp [M]; nlinarith only [mul_nonneg hA (sq_nonneg K), sq_nonneg K]
  have eB : (1+2*A)*K^2 ≤ M := by dsimp [M]; nlinarith only [mul_nonneg hA (sq_nonneg K), sq_nonneg K]
  have eD : (4+4*A)*K^2 ≤ M := by dsimp [M]; linarith
  let S := p.2*a^2
  let Q := a^2+2*p.2*a*b
  let L := 4*a*b+2*p.2*(b^2+a*d)
  have hs : |S| ≤ M/v := by
    dsimp only [S]
    rw [abs_mul, abs_of_nonneg hr, abs_pow]
    calc
      _ ≤ (A*u)*(K/W)^2 := by gcongr
      _ = A*K^2/v := by rw [div_pow,hW₂]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right eA hv.le
  have hq : |Q| ≤ M/v^2 := by
    have h := abs_add_le (a^2) (2*p.2*a*b)
    simp only [abs_mul, abs_pow, abs_of_nonneg hr, show |(2:ℝ)| = 2 by norm_num] at h
    calc
      _ ≤ |a|^2+2*p.2*|a| * |b| := h
      _ ≤ (K/W)^2+2*(A*u)*(K/W)*(K/(W*v)) := by gcongr
      _ = K^2/(u*v)+2*A*K^2/v^2 := by
        rw [div_pow,hW₂]
        field_simp
        rw [hW₂]
        ring
      _ ≤ K^2/v^2+2*A*K^2/v^2 := by rw [pow_two v]; gcongr
      _ ≤ _ := by rw [show K^2/v^2+2*A*K^2/v^2 = ((1+2*A)*K^2)/v^2 by ring]
                  exact div_le_div_of_nonneg_right eB (sq_nonneg v)
  have hl : |L| ≤ M/v^3 := by
    have h₁ := abs_add_le (4*a*b) (2*p.2*(b^2+a*d))
    have h₂ := abs_add_le (b^2) (a*d)
    simp only [abs_mul, abs_pow, abs_of_nonneg hr, show |(2:ℝ)| = 2 by norm_num,
      show |(4:ℝ)| = 4 by norm_num] at h₁ h₂
    calc
      _ ≤ 4*|a| * |b|+2*p.2*(|b|^2+|a| * |d|) :=
        h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*p.2 by positivity)))
      _ ≤ 4*(K/W)*(K/(W*v))+2*(A*u)*((K/(W*v))^2+(K/W)*(K/(W*v^2))) := by gcongr
      _ = 4*K^2/(u*v^2)+4*A*K^2/v^3 := by field_simp; rw [hW₂]; ring
      _ ≤ 4*K^2/(v*v^2)+4*A*K^2/v^3 := by gcongr
      _ ≤ _ := by rw [show 4*K^2/(v*v^2)+4*A*K^2/v^3 = ((4+4*A)*K^2)/v^3 by ring]
                  exact div_le_div_of_nonneg_right eD (by positivity)
  obtain ⟨e₁,e₂,e₃⟩ := radial_gamma_jets hB hg hf eg hp
  change partialV B g p = g p*S at e₁
  change partialV B (partialV B g) p = g p*(Q+S^2) at e₂
  change partialV B (partialV B (partialV B g)) p = g p*(L+3*S*Q+S^3) at e₃
  have hg₁ : |partialV B g p| ≤ T*w/v := by
    rw [e₁,abs_mul]
    calc
      _ ≤ (K*w)*(M/v) := by gcongr
      _ = (K*M)*w/v := by ring
      _ ≤ _ := by
        have hm : M ≤ M+3*M^2+M^3 := by nlinarith only [sq_nonneg M, pow_nonneg hCM.le 3]
        have hb := mul_le_mul_of_nonneg_left hm hK.le
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hw) hv.le
  have hg₂ : |partialV B (partialV B g) p| ≤ T*w/v^2 := by
    rw [e₂,abs_mul]
    calc
      _ ≤ |g p| * (|Q|+|S|^2) := by
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq (by rw [abs_pow])) (abs_nonneg _)
      _ ≤ (K*w)*(M/v^2+(M/v)^2) := by gcongr
      _ = (K*(M+M^2))*w/v^2 := by ring
      _ ≤ _ := by
        have hm : M+M^2 ≤ M+3*M^2+M^3 := by nlinarith only [sq_nonneg M, pow_nonneg hCM.le 3]
        have hb := mul_le_mul_of_nonneg_left hm hK.le
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hw) (sq_nonneg v)
  have hg₃ : |partialV B (partialV B (partialV B g)) p| ≤ T*w/v^3 := by
    rw [e₃,abs_mul]
    calc
      _ ≤ |g p| * (|L|+3*|S| * |Q|+|S|^3) := by
        have h₁ := abs_add_le L (3*S*Q)
        have h₂ := abs_add_le (L+3*S*Q) (S^3)
        simp only [abs_mul, abs_pow, show |(3:ℝ)| = 3 by norm_num] at h₁ h₂
        exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (abs_nonneg _)
      _ ≤ (K*w)*(M/v^3+3*(M/v)*(M/v^2)+(M/v)^3) := by gcongr
      _ = _ := by dsimp [T]; ring
  obtain ⟨eh₂,eh₃⟩ := bondi_gammabar_higher_equations hB (hg.of_le (by norm_num)) eh hp
  have hC₁ : |Λ| * K*A ≤ C := by
    dsimp [C]
    nlinarith only [hT, mul_nonneg (abs_nonneg Λ) hK.le,
      mul_nonneg (abs_nonneg Λ) hT, mul_nonneg (abs_nonneg Λ) (mul_nonneg hT hA)]
  have hC₂ : |Λ| * (T*A+K) ≤ C := by
    dsimp [C]
    nlinarith only [hT,mul_nonneg (abs_nonneg Λ) hT,
      mul_nonneg (abs_nonneg Λ) (mul_nonneg hT hA),
      mul_nonneg (abs_nonneg Λ) (mul_nonneg hK.le hA)]
  have hC₃ : |Λ| * (T*A+2*T) ≤ C := by
    dsimp [C]
    nlinarith only [hT,mul_nonneg (abs_nonneg Λ) hK.le,
      mul_nonneg (abs_nonneg Λ) (mul_nonneg hT hA),
      mul_nonneg (abs_nonneg Λ) (mul_nonneg hK.le hA)]
  have hku : 1 ≤ u/v := (one_le_div hv).mpr hvu
  have hgu : K*w ≤ K*w*u/v := by
    rw [mul_div_assoc]; exact le_mul_of_one_le_right (by positivity) hku
  have htu : 2*(T*w/v) ≤ 2*T*w*u/v^2 := by
    calc
      _ ≤ (2*(T*w/v))*(u/v) := le_mul_of_one_le_right (by positivity) hku
      _ = _ := by ring
  interval_cases k
  · simp only [Function.iterate_one, Nat.sub_self, pow_zero, div_one, pow_one]
    refine ⟨hg₁.trans (by gcongr), ?_⟩
    rw [eh hp,abs_mul,abs_neg,abs_mul,abs_of_nonneg hr]
    calc
      _ ≤ |Λ| * ((K*w)*(A*u)) := by gcongr
      _ = (|Λ| * K*A)*w*u := by ring
      _ ≤ _ := by gcongr
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.reduceSub, pow_one]
    refine ⟨hg₂.trans (by gcongr), ?_⟩
    rw [eh₂,abs_mul,abs_neg]
    calc
      _ ≤ |Λ| * (|partialV B g p| * p.2+|g p|) := by
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hr])) (abs_nonneg _)
      _ ≤ |Λ| * ((T*w/v)*(A*u)+K*w*u/v) :=
        mul_le_mul_of_nonneg_left (add_le_add (by gcongr) (hg₀.trans hgu)) (abs_nonneg _)
      _ = (|Λ| * (T*A+K))*w*u/v := by ring
      _ ≤ _ := by gcongr
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.reduceSub]
    refine ⟨hg₃.trans (by gcongr), ?_⟩
    rw [eh₃,abs_mul,abs_neg]
    calc
      _ ≤ |Λ| * (|partialV B (partialV B g) p| * p.2+2*|partialV B g p|) := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq ?_) (abs_nonneg _)
        rw [abs_mul, abs_mul, abs_of_nonneg hr, show |(2:ℝ)| = 2 by norm_num]
      _ ≤ |Λ| * ((T*w/v^2)*(A*u)+2*T*w*u/v^2) := by
        apply mul_le_mul_of_nonneg_left (add_le_add (by gcongr) (le_trans (by gcongr) htu)) (abs_nonneg _)
      _ = (|Λ| * (T*A+2*T))*w*u/v^2 := by ring
      _ ≤ _ := by gcongr

end CriticalCollapse.Cond
