module

public import CriticalCollapse.Proofs.Rho254.Ext2

@[expose] public section
namespace CriticalCollapse.Rho260
open Set YClass Rho254 Core239

/-- Graph node GT-CT-MAIN#rho-extension (a):
the quadratic extension is linear on its source C2 domain. -/
theorem ext2_linear {ρ : ℝ} (hρ : 0 < ρ) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 ρ)) (hg : ContDiffOn ℝ 2 g (Icc 0 ρ)) (a b : ℝ) :
    EqOn (ext2 ρ (fun x => a*f x+b*g x))
      (fun x => a*ext2 ρ f x+b*ext2 ρ g x) (Icc 0 1) := by
  let q := fun x => a*f x+b*g x
  have hq : ContDiffOn ℝ 2 q (Icc 0 ρ) := (contDiffOn_const.mul hf).add (contDiffOn_const.mul hg)
  have hρm : ρ ∈ Icc (0:ℝ) ρ := ⟨hρ.le,le_rfl⟩
  have hu := uniqueDiffOn_Icc hρ
  have hj (m : ℕ) (hm : m ≤ 2) : iteratedDerivWithin m q (Icc 0 ρ) ρ =
      a*iteratedDerivWithin m f (Icc 0 ρ) ρ+b*iteratedDerivWithin m g (Icc 0 ρ) ρ := by
    have hfm : ContDiffWithinAt ℝ (m:WithTop ℕ∞) f (Icc 0 ρ) ρ := (hf.of_le (by exact_mod_cast hm)) ρ hρm
    have hgm : ContDiffWithinAt ℝ (m:WithTop ℕ∞) g (Icc 0 ρ) ρ := (hg.of_le (by exact_mod_cast hm)) ρ hρm
    rw [show q = (fun x => a*f x+b*g x) from rfl,
      iteratedDerivWithin_fun_add hρm hu (contDiffWithinAt_const.mul hfm) (contDiffWithinAt_const.mul hgm),
      iteratedDerivWithin_const_mul hρm hu a hfm,iteratedDerivWithin_const_mul hρm hu b hgm]
  have hfirst : taylorFirst ρ q ρ = a*taylorFirst ρ f ρ+b*taylorFirst ρ g ρ := by
    rw [(taylorExtension_jets hρ hq).2.2.2.2 hρm,
      (taylorExtension_jets hρ hf).2.2.2.2 hρm,(taylorExtension_jets hρ hg).2.2.2.2 hρm]
    simpa only [iteratedDerivWithin_one] using hj 1 (by norm_num)
  have hsecond : taylorSecond ρ q ρ = a*taylorSecond ρ f ρ+b*taylorSecond ρ g ρ := by
    simp only [taylorSecond_of_ge hρ.le le_rfl]
    exact hj 2 le_rfl
  intro x hx
  dsimp only
  by_cases hxr : x ≤ ρ
  · rw [ext2_eqOn hρ hq ⟨hx.1,hxr⟩,ext2_eqOn hρ hf ⟨hx.1,hxr⟩,
      ext2_eqOn hρ hg ⟨hx.1,hxr⟩]
  · rw [ext2_of_ge hρ hq (le_of_not_ge hxr),ext2_of_ge hρ hf (le_of_not_ge hxr),
      ext2_of_ge hρ hg (le_of_not_ge hxr),hfirst,hsecond]
    dsimp [q]
    ring

end CriticalCollapse.Rho260
