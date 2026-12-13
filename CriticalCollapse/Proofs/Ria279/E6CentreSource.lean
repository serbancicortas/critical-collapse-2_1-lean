module

public import CriticalCollapse.Proofs.Ria279.E6CentreWeights
public import CriticalCollapse.Proofs.Ria279.C2SecondSource
public import CriticalCollapse.Proofs.Ria279.C2CrudeRadius

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node C2PHI-MAIN, E6 at Gamma (C2PHI-I L376–399):
the source scalar estimates give local weighted majorants on each
compact triangle; both actual higher weighted centre derivatives vanish. -/
theorem c2phiMain_weightedThird_centre_source {Λ c K C uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (hp : ∀ p ∈ (regionK (c^2) K uIn), |partialV (regionK (c^2) K uIn) r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ (regionK (c^2) K uIn), |partialU (regionK (c^2) K uIn) r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ (regionK (c^2) K uIn), |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn))
    (hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2)) :
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    ∀ p ∈ D, p.1 = p.2 →
      partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p = 0 := by
  intro D f
  let CG := 7*C+8*|Λ| *C^2
  let A := 4*CG+16*C
  let B := 4*CG+2*A
  let T := 1+32*C+4*A+A+B+(4*C+(3/2)*A)
  let L := (4/3)*T+4*T+4*T^2+2*|Λ| *C
  let J := (|Λ|/2)*(C*(1+L)+3*C/4)
  let CF := (2*C+(|Λ|/2)*C)+(2*C+4*J)+4*C
  let CN := CF+3*T+((|Λ|/2)*C)*T+(4*J)*T
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have H := c2phiMain_scalarSecond_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hf3 : ContDiffOn ℝ 3 f D := hφ3.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0)
  intro p hpD hdg
  obtain ⟨u,v,huv,hpT,hsub⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 p hpD
  let Z := fun q : ℝ × ℝ => |q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2)
  let W := fun q : ℝ × ℝ => |q.1|^(c^2)*|q.2|^(-c^2-1)
  have cZ : ContinuousOn Z (centreTriangle u v) :=
    ((continuous_abs.comp continuous_fst).continuousOn.rpow_const
      (fun q hq => Or.inl (abs_pos.mpr (hsub hq).2.1.ne).ne')).mul
      ((continuous_abs.comp continuous_snd).continuousOn.rpow_const
        (fun q hq => Or.inl (abs_pos.mpr (hD0 (hsub hq)).2.ne).ne'))
  have cW : ContinuousOn W (centreTriangle u v) :=
    ((continuous_abs.comp continuous_fst).continuousOn.rpow_const
      (fun q hq => Or.inl (abs_pos.mpr (hsub hq).2.1.ne).ne')).mul
      ((continuous_abs.comp continuous_snd).continuousOn.rpow_const
        (fun q hq => Or.inl (abs_pos.mpr (hD0 (hsub hq)).2.ne).ne'))
  have hrp : r p = 0 := by
    have eq : p = (p.1,p.1) := Prod.ext rfl hdg.symm
    rw [eq]
    exact (hΓ p.1 (by simpa only [← eq] using hpD)).1
  apply c2phiMain_weightedThird_centre_weights (A := T) (B := 2*CN) (Z := Z) (W := W)
    huv hs.2.1 (hs.2.2.2.1.of_le (by norm_num)) (hf3.of_le (by norm_num)) hsub hT
    (by positivity) (fun q hq => (hdata.1 q (hsub hq)).1) cZ cW ?_ hpT hrp
  intro q hqT
  have hqD := hsub hqT
  have hf0 := (E q hqD).2.2.2.1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hT)
  have hfv := (E q hqD).2.2.2.2.2.1
  have hfvv := (H q hqD).1
  change |f q| ≤ T*((r q)^3*Z q) at hf0
  change |partialV D f q| ≤ T*(r q)^2*Z q at hfv
  change |partialV D (partialV D f) q| ≤ 2*CN*r q*|q.1|^(c^2)*|q.2|^(-c^2-1) at hfvv
  exact ⟨by nlinarith only [hf0],hfv,by dsimp only [W]; nlinarith only [hfvv]⟩

end CriticalCollapse.Ria279
