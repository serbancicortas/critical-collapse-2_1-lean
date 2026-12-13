module

public import CriticalCollapse.Proofs.Ri211.Region
public import CriticalCollapse.Proofs.Riabc272.Root
public import CriticalCollapse.Proofs.LocexRi184.Scaling

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Ri211 Riabc272

/-- Graph node P:main-proposition-region-i#bootstrap-closure-I
(arXiv v1 L.968–973,L1109): the frozen Region I is exactly the general-K
region of the landed bootstrap theorem, at the prescribed K(c,Lambda). -/
theorem regionI_eq_regionK {c Λ uIn : ℝ} (hc : 0 < c^2) :
    regionI c Λ uIn = regionK (c^2) ((4:ℝ)^zC c*|Λ|^(1/c^2)) uIn := by
  have he : 1+alphaC c/c^2 = c^2+2 := by
    rw [alphaC,mul_div_cancel_left₀ _ hc.ne']
    ring
  ext p
  simp only [regionI,regionK,mem_ofPred_eq,he]

/-- Graph node P:main-proposition-region-i#bootstrap-closure-I
(arXiv v1 L.1170): the displayed final energy exponent is exactly twice
the source delta1. -/
theorem regionI_finalEnergyExponent {c : ℝ} (hc : 0 < c^2) :
    2*((1-c^2)*(3+2*c^2)/2) = 2-alphaC c+alphaC c*(1-c^2)/c^2 := by
  have hcn : c ≠ 0 := by intro h; simp only [h,zero_pow (by decide : (2:ℕ) ≠ 0),lt_self_iff_false] at hc
  unfold alphaC
  field_simp [hcn]
  ring

end CriticalCollapse.Ria279
