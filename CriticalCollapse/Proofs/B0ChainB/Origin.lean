module

public import CriticalCollapse.Proofs.B0x287.Gauge
public import CriticalCollapse.Proofs.B0.Mono

@[expose] public section

namespace CriticalCollapse.B0ChainB

open Set B0 B0x287

/--: at the centre the wave equation and the
vanishing radius equate the two scalar partials. Thus the initial radial
scalar derivative equals the centre trace derivative. All derivatives are within
the actual triangle, including the initial corner. -/
theorem origin_radialDerivative {Λ rIn vStar d : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hvStar : 0 < vStar) (hvr : vStar ≤ 2 * rIn)
    (hsol : IsDoubleNullSolution 3 Λ (gaugeD rIn vStar) Ω r φ)
    (hrΓ : ∀ s ∈ Ico 0 vStar, r (s,s) = 0)
    (hrC : ∀ v ∈ Icc 0 (2 * rIn), r (0,v) = v / 2)
    (hφΓ : HasDerivWithinAt (fun s => φ (s,s)) d (Ico 0 vStar) 0) :
    derivWithin (fun ρ => φ (0,2 * ρ)) (Icc 0 rIn) 0 = d := by
  let D := gaugeD rIn vStar
  have hrIn : 0 < rIn := by linarith
  have h0 : ((0 : ℝ),0) ∈ D := ⟨⟨le_rfl,le_rfl,by linarith⟩,hvStar⟩
  have hrD := hsol.2.2.2.1.differentiableOn (by norm_num) _ h0
  have hφD := hsol.2.2.2.2.1.differentiableOn (by norm_num) _ h0
  have hdiagMap : MapsTo (fun s : ℝ => (s,s)) (Ico 0 vStar) D :=
    fun s hs => ⟨⟨hs.1,le_rfl,hs.2.le.trans hvr⟩,hs.2⟩
  have hdiag : ∀ f : ℝ × ℝ → ℝ, DifferentiableWithinAt ℝ f D (0,0) →
      HasDerivWithinAt (fun s => f (s,s))
        (partialU D f (0,0) + partialV D f (0,0)) (Ico 0 vStar) 0 := by
    intro f hf
    have hh := hf.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => (s,s)) 0
      ((hasDerivWithinAt_id 0 (Ico 0 vStar)).prodMk (hasDerivWithinAt_id 0 (Ico 0 vStar))) hdiagMap
    have hc : fderivWithin ℝ f D (0,0) (1,1) =
        partialU D f (0,0) + partialV D f (0,0) := by
      change _ = fderivWithin ℝ f D (0,0) (1,0) + fderivWithin ℝ f D (0,0) (0,1)
      rw [← map_add]
      congr 1
      ext <;> norm_num
    rw [hc] at hh
    exact hh
  have hU := uniqueDiffOn_Ico (0 : ℝ) vStar 0 ⟨le_rfl,hvStar⟩
  have hrd : partialU D r (0,0) + partialV D r (0,0) = 0 := by
    have hz : HasDerivWithinAt (fun s => r (s,s)) 0 (Ico 0 vStar) 0 :=
      (hasDerivWithinAt_const 0 (Ico 0 vStar) (0 : ℝ)).congr
        (fun s hs => hrΓ s hs) (hrΓ 0 ⟨le_rfl,hvStar⟩)
    exact hU.eq_deriv _ (hdiag r hrD) hz
  have hvMap : MapsTo (fun v : ℝ => (0,v)) (Icc 0 (2 * rIn)) D :=
    fun v hv => ⟨⟨le_rfl,hv.1,hv.2⟩,hvStar⟩
  have hrv : partialV D r (0,0) = 1 / 2 := by
    have hv := hasDerivWithinAt_vslice hrD hvMap
    have hh : HasDerivWithinAt (fun v : ℝ => r (0,v)) (1 / 2) (Icc 0 (2 * rIn)) 0 :=
      ((hasDerivWithinAt_id 0 (Icc 0 (2 * rIn))).div_const 2).congr
        (fun v hv => hrC v hv) (hrC 0 ⟨le_rfl,by linarith⟩)
    exact (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < 2 * rIn) 0
      ⟨le_rfl,by linarith⟩).eq_deriv _ hv hh
  have hsum : partialU D φ (0,0) + partialV D φ (0,0) = d :=
    hU.eq_deriv _ (hdiag φ hφD) hφΓ
  have hw := (hsol.2.2.2.2.2.2 (0,0) h0).1
  have hr0 := hrΓ 0 ⟨le_rfl,hvStar⟩
  have hru : partialU D r (0,0) = -(1 / 2) := by linarith
  have hd : 2 * partialV D φ (0,0) = d := by
    change 2 * r (0,0) * partialU D (partialV D φ) (0,0) =
      -(partialU D r (0,0) * partialV D φ (0,0)) - partialV D r (0,0) * partialU D φ (0,0) at hw
    rw [hr0,hrv,hru] at hw
    nlinarith
  have hMap : MapsTo (fun ρ : ℝ => ((0 : ℝ),2 * ρ)) (Icc 0 rIn) D :=
    fun ρ hρ => ⟨⟨le_rfl,by linarith [hρ.1],by linarith [hρ.2]⟩,hvStar⟩
  have hcurve : HasDerivWithinAt (fun ρ : ℝ => ((0 : ℝ),2 * ρ))
      ((0 : ℝ),2) (Icc 0 rIn) 0 := by
    simpa only [mul_one,id_eq] using
      (hasDerivWithinAt_const 0 (Icc 0 rIn) (0 : ℝ)).prodMk
        ((hasDerivWithinAt_id 0 (Icc 0 rIn)).const_mul 2)
  have hh := hφD.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq
    (f := fun ρ : ℝ => ((0 : ℝ),2 * ρ)) 0 hcurve hMap (by simp)
  have hcoef : fderivWithin ℝ φ D (0,0) (0,2) = 2 * partialV D φ (0,0) := by
    change _ = 2 * fderivWithin ℝ φ D (0,0) (0,1)
    rw [show ((0,2) : ℝ × ℝ) = (2 : ℝ) • ((0,1) : ℝ × ℝ) by ext <;> norm_num,map_smul]
    rfl
  rw [hcoef,hd] at hh
  exact hh.derivWithin (uniqueDiffOn_Icc hrIn 0 ⟨le_rfl,hrIn.le⟩)

end CriticalCollapse.B0ChainB
