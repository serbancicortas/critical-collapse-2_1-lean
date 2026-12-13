module

public import CriticalCollapse.Proofs.AxcEU.CornerBounds
public import CriticalCollapse.Proofs.AxcEU.Restriction
public import CriticalCollapse.Proofs.Defs146.Axc2bData

@[expose] public section

namespace CriticalCollapse.Defs146

open Set AxcLip AxcEU AxcK3Verified

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.781,L.806), C1-step
input: C2 scalar edge data make the first scalar traces Lipschitz, with
one constant selected on the original closed edge interval. -/
theorem gtCtAxc2b_edge_lipschitz {η : ℝ} (hη : 0 < η) {P Q : ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P (Icc 0 η)) (hQ : ContDiffOn ℝ 1 Q (Icc 0 η)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 η,
      |P t-P 0| ≤ L*t ∧ |Q t-Q 0| ≤ L*t := by
  have hDP := (hP.derivWithin (m := 0) (uniqueDiffOn_Icc hη) (by norm_num)).continuousOn
  have hDQ := (hQ.derivWithin (m := 0) (uniqueDiffOn_Icc hη) (by norm_num)).continuousOn
  obtain ⟨Lp,hLp⟩ := isCompact_Icc.exists_bound_of_continuousOn hDP
  obtain ⟨Lq,hLq⟩ := isCompact_Icc.exists_bound_of_continuousOn hDQ
  let L := max 0 (max Lp Lq)
  have hL : 0 ≤ L := le_max_left _ _
  have hpL : Lp ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hqL : Lq ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,hL,?_⟩
  intro t ht
  have hp := (convex_Icc (0:ℝ) η).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hP.differentiableOn (by norm_num) x hx).hasDerivWithinAt)
    (fun x hx => (hLp x hx).trans hpL) (show (0:ℝ)∈Icc 0 η from ⟨le_rfl,hη.le⟩) ht
  have hq := (convex_Icc (0:ℝ) η).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hQ.differentiableOn (by norm_num) x hx).hasDerivWithinAt)
    (fun x hx => (hLq x hx).trans hqL) (show (0:ℝ)∈Icc 0 η from ⟨le_rfl,hη.le⟩) ht
  exact ⟨by simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] using hp,
    by simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] using hq⟩

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.781,L.806), input
from the landed C1 solution: its scalar first derivatives approach their
compatible corner values at a linear rate when the prescribed traces are C1.
The proof restricts the SAME solution to max(x,y), so its constant precedes
the evaluation point and no second scalar derivative bound is assumed. -/
theorem gtCtAxc2b_c1_vertex_lipschitz {e : Edges} {η ηe a E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a a E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀+G)*η ≤ (1/50)*a)
    (Q : Field η) (hIF : IsIFSystem e ηe Λ U Q)
    (hc : a*e.q₂ 0=a*e.p₁ 0)
    (hP : ContDiffOn ℝ 1 e.p₁ (Icc 0 η)) (hQ : ContDiffOn ℝ 1 e.q₂ (Icc 0 η)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Domain η,
      |U.p z-e.p₁ 0| ≤ C*max z.val.1 z.val.2 ∧
      |Q z-e.q₂ 0| ≤ C*max z.val.1 z.val.2 := by
  obtain ⟨L,hL,hLip⟩ := gtCtAxc2b_edge_lipschitz hη hP hQ
  have ha : 0 < a := he.a_pos
  have hE : 0 ≤ E₀ := by linarith [he.bound_one]
  have hG : 0 ≤ G := (norm_nonneg U.gr).trans hU.1
  let γ := slopeGamma a a
  let K := 1+3*(1+2*γ)^2
  let C := K*(L+2*(|e.p₁ 0|+|e.q₂ 0|)*(E₀+G)/a)
  have hC : 0 ≤ C := by dsimp [C,K]; positivity
  refine ⟨C,hC,?_⟩
  intro z
  let δ := max z.val.1 z.val.2
  have hδ : 0 < δ := by
    by_contra hn
    have hx : z.val.1=0 := by have := le_max_left z.val.1 z.val.2; linarith [z.property.1.1.1]
    have hy : z.val.2=0 := by have := le_max_right z.val.1 z.val.2; linarith [z.property.1.2.1]
    exact z.property.2 (Prod.ext hx hy)
  have hδη : δ ≤ η := max_le z.property.1.1.2 z.property.1.2.2
  have hδe : δ ≤ ηe := hδη.trans hηe
  have hgeoδ : (E₀+G)*δ ≤ (1/50)*min a a := by
    rw [min_self]
    exact (mul_le_mul_of_nonneg_left hδη (add_nonneg hE hG)).trans hgeo
  let Uδ := restrictInput hδη U
  let Qδ := restrictField hδη Q
  have hUδ : InBall PiBound G Uδ := restrictInput_inBall hδη hU
  have hIFδ : IsIFSystem e ηe Λ Uδ Qδ := ifSystem_restrict hδη hIF
  have heP : ∀ x ∈ Icc 0 δ, |e.p₁ x-e.p₁ 0| ≤ L*δ := by
    intro x hx
    exact ((hLip x ⟨hx.1,hx.2.trans hδη⟩).1).trans (mul_le_mul_of_nonneg_left hx.2 hL)
  have heQ : ∀ y ∈ Icc 0 δ, |e.q₂ y-e.q₂ 0| ≤ L*δ := by
    intro y hy
    exact ((hLip y ⟨hy.1,hy.2.trans hδη⟩).2).trans (mul_le_mul_of_nonneg_left hy.2 hL)
  obtain ⟨hp,hq⟩ := ifSystem_corner_norm_bound he hδ hδe Uδ hUδ hgeoδ Qδ hIFδ
    (mul_nonneg hL hδ.le) hc heP heQ
  let zδ : Domain δ := ⟨z.val,⟨⟨z.property.1.1.1,le_max_left _ _⟩,
      ⟨z.property.1.2.1,le_max_right _ _⟩⟩,z.property.2⟩
  have hpval := (Uδ.p-constantField δ (e.p₁ 0)).norm_coe_le_norm zδ
  have hqval := (Qδ-constantField δ (e.q₂ 0)).norm_coe_le_norm zδ
  rw [Real.norm_eq_abs] at hpval hqval
  change |U.p z-e.p₁ 0| ≤ ‖Uδ.p-constantField δ (e.p₁ 0)‖ at hpval
  change |Q z-e.q₂ 0| ≤ ‖Qδ-constantField δ (e.q₂ 0)‖ at hqval
  have heq : K*(L*δ+2*(|e.p₁ 0|+|e.q₂ 0|)*((E₀+G)*δ)/min a a)=C*δ := by
    rw [min_self]
    dsimp [C]
    ring
  change ‖Uδ.p-constantField δ (e.p₁ 0)‖ ≤
    K*(L*δ+2*(|e.p₁ 0|+|e.q₂ 0|)*((E₀+G)*δ)/min a a) at hp
  change ‖Qδ-constantField δ (e.q₂ 0)‖ ≤
    K*(L*δ+2*(|e.p₁ 0|+|e.q₂ 0|)*((E₀+G)*δ)/min a a) at hq
  rw [heq] at hp hq
  exact ⟨hpval.trans hp,hqval.trans hq⟩

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.762–763,L.806),
algebra step: compatible constant terms and linear vertex deviations make
the wave-equation quotient bounded despite r vanishing linearly. -/
theorem gtCtAxc2b_waveQuotient_bound {a C K δ R A B P Q p0 q0 : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hR : a*δ/2 ≤ R) (hA : a/2 ≤ A ∧ A ≤ 2*a) (hB : a/2 ≤ B ∧ B ≤ 2*a)
    (hDA : |A-a| ≤ K*δ) (hDB : |B-a| ≤ K*δ) (hc : a*q0=a*p0)
    (hP : |P-p0| ≤ C*δ) (hQ : |Q-q0| ≤ C*δ) :
    |(B*Q-A*P)/(2*R)| ≤ 4*C+(|p0|+|q0|)*K/a := by
  have hAp : 0 ≤ A := by linarith [hA.1]
  have hBp : 0 ≤ B := by linarith [hB.1]
  have hRp : 0 < R := (by positivity : 0<a*δ/2).trans_le hR
  have hmis : |B*q0-A*p0| ≤ (|p0|+|q0|)*K*δ := by
    have he : B*q0-A*p0=(B-a)*q0-(A-a)*p0 := by linear_combination hc
    rw [he]
    calc
      _ ≤ |(B-a)*q0|+|(A-a)*p0| := abs_sub _ _
      _ = |B-a| * |q0|+|A-a| * |p0| := by rw [abs_mul,abs_mul]
      _ ≤ (K*δ) * |q0|+(K*δ) * |p0| := by gcongr
      _ = _ := by ring
  have hnum : |B*Q-A*P| ≤ (4*a*C+(|p0|+|q0|)*K)*δ := by
    have he : B*Q-A*P=B*(Q-q0)-A*(P-p0)+(B*q0-A*p0) := by ring
    rw [he]
    calc
      _ ≤ |B*(Q-q0)-A*(P-p0)|+|B*q0-A*p0| := abs_add_le _ _
      _ ≤ (|B*(Q-q0)|+|A*(P-p0)|)+|B*q0-A*p0| :=
        add_le_add (abs_sub _ _) le_rfl
      _ = (B * |Q-q0|+A * |P-p0|)+|B*q0-A*p0| := by
        rw [abs_mul,abs_mul,abs_of_nonneg hAp,abs_of_nonneg hBp]
      _ ≤ ((2*a)*(C*δ)+(2*a)*(C*δ))+(|p0|+|q0|)*K*δ := by gcongr <;> linarith [hA.2,hB.2]
      _ = _ := by ring
  have hcoef : 0 ≤ 4*C+(|p0|+|q0|)*K/a := by positivity
  rw [abs_div,abs_of_pos (by positivity : 0<2*R),div_le_iff₀ (by positivity : 0<2*R)]
  calc
    _ ≤ (4*a*C+(|p0|+|q0|)*K)*δ := hnum
    _ = (4*C+(|p0|+|q0|)*K/a)*(a*δ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hR]) hcoef

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.762–763,L.806):
the actual wave-equation mixed-derivative quotient of the landed C1
solution is bounded on the entire punctured quadrant under the source C2
edge regularity. No bound on any second scalar derivative is a premise. -/
theorem gtCtAxc2b_mixed_quotient_bounded {e : Edges} {η ηe a E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a a E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀+G)*η ≤ (1/50)*a)
    (Q : Field η) (hIF : IsIFSystem e ηe Λ U Q)
    (hc : a*e.q₂ 0=a*e.p₁ 0)
    (hP : ContDiffOn ℝ 1 e.p₁ (Icc 0 η)) (hQ : ContDiffOn ℝ 1 e.q₂ (Icc 0 η)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Domain η,
      |(radiusB η (reconstructedR e U) z.val*Q z -
        radiusA η (reconstructedR e U) z.val*U.p z)/(2*reconstructedR e U z.val)| ≤ B := by
  obtain ⟨C,hC,hvertex⟩ := gtCtAxc2b_c1_vertex_lipschitz he hη hηe U hU hgeo Q hIF hc hP hQ
  have ha : 0 < a := he.a_pos
  have hE : 0 ≤ E₀ := by linarith [he.bound_one]
  have hG : 0 ≤ G := (norm_nonneg U.gr).trans hU.1
  let B := 4*C+(|e.p₁ 0|+|e.q₂ 0|)*(E₀+G)/a
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro z
  let δ := max z.val.1 z.val.2
  have hδ : 0 < δ := by
    by_contra hn
    have hx : z.val.1=0 := by have := le_max_left z.val.1 z.val.2; linarith [z.property.1.1.1]
    have hy : z.val.2=0 := by have := le_max_right z.val.1 z.val.2; linarith [z.property.1.2.1]
    exact z.property.2 (Prod.ext hx hy)
  have hxδ : z.val.1 ≤ δ := le_max_left _ _
  have hyδ : z.val.2 ≤ δ := le_max_right _ _
  have hgeo' : (E₀+G)*η ≤ (1/50)*min a a := by simpa only [min_self] using hgeo
  let R := reconstructedRadius he hη hηe U hU hgeo'
  have hA : a/2 ≤ radiusA η R.r z.val ∧ radiusA η R.r z.val ≤ 2*a := by
    have hh := R.bound_A z.val z.property.1
    constructor <;> linarith [hh.1,hh.2]
  have hB' : a/2 ≤ radiusB η R.r z.val ∧ radiusB η R.r z.val ≤ 2*a := by
    have hh := R.bound_B z.val z.property.1
    constructor <;> linarith [hh.1,hh.2]
  have hDA : |radiusA η R.r z.val-a| ≤ (E₀+G)*δ := by
    change |radiusA η (reconstructedR e U) z.val-a| ≤ _
    rw [reconstructedR_A he hη hηe U z.property.1]
    have hh := coefficientA_slope_bound he hηe hU z.property.1.1 z.property.1.2
    nlinarith [mul_le_mul_of_nonneg_left hxδ hG,mul_le_mul_of_nonneg_left hyδ hE]
  have hDB : |radiusB η R.r z.val-a| ≤ (E₀+G)*δ := by
    change |radiusB η (reconstructedR e U) z.val-a| ≤ _
    rw [reconstructedR_B he hη hηe U z.property.1]
    have hh := coefficientB_slope_bound he hηe hU z.property.1.1 z.property.1.2
    nlinarith [mul_le_mul_of_nonneg_left hxδ hE,mul_le_mul_of_nonneg_left hyδ hG]
  have hrad : a*δ/2 ≤ R.r z.val := by
    have hh := radius_half_linear R z.property.1
    have hsum : δ ≤ z.val.1+z.val.2 :=
      max_le (by linarith [z.property.1.2.1]) (by linarith [z.property.1.1.1])
    nlinarith [mul_le_mul_of_nonneg_left hsum ha.le]
  exact gtCtAxc2b_waveQuotient_bound ha hC (add_nonneg hE hG) hδ hrad hA hB'
    hDA hDB hc (hvertex z).1 (hvertex z).2

end CriticalCollapse.Defs146
