module

public import CriticalCollapse.Proofs.Upg277.AreaLpTransport
public import CriticalCollapse.Proofs.Upg277.AreaACTransport
public import CriticalCollapse.Proofs.Upg277.AreaWeakJets
public import CriticalCollapse.Proofs.CextO3.AreaToModel
public import Mathlib.Analysis.Calculus.Deriv.CompMul

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory
open scoped ENNReal Pointwise

/-- Graph node C3-D1, exact model-coordinate jets
(502): linear coordinate scaling gives
the factor c^j for every within-domain jet. No C4 scalar regularity is
needed, so the identity applies to the source Sobolev fourth jet. -/
theorem c3D1_iterated_scale {f : ℝ → ℝ} {S : Set ℝ} (c : ℝ) (j : ℕ)
    {x : ℝ} (hx : x ∈ S) :
    iteratedDerivWithin j (fun v => f (c*v)) S x =
      c^j*iteratedDerivWithin j f (c • S) (c*x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have he : EqOn (iteratedDerivWithin j (fun v => f (c*v)) S)
        (fun v => c^j*iteratedDerivWithin j f (c • S) (c*v)) S := fun _ hv => ih hv
    rw [iteratedDerivWithin_succ,derivWithin_congr he (he hx),derivWithin_const_mul_field,
      derivWithin_comp_mul_left]
    simp only [smul_eq_mul,iteratedDerivWithin_succ,pow_succ]
    ring

/-- Graph node C3-D1, model-gauge Sobolev transport
: the exact half-radius
model datum retains the AC third jet, all weak derivative identities and
all four Sobolev jets for 0<p<23/9. No C4 premise is introduced. -/
theorem c3D1_model_sobolev_of_area_inputs {R : ℝ} {d : ℝ → ℝ}
    (hR : 0 < R) (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 d (Icc 0 R)) 0 R)
    (hp : ∀ p : ℝ, 0 < p → p < 23/9 →
      MemLp (iteratedDerivWithin 4 d (Icc 0 R)) (ENNReal.ofReal p) (volume.restrict (Icc 0 R))) :
    let f := fun v => d (v/2)
    let I := Icc 0 (2*R)
    ContDiffOn ℝ 3 f I ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f I) 0 (2*R) ∧
    (∀ j : ℕ, j ≤ 4 → ∀ p : ℝ, 0 < p → p < 23/9 →
      MemLp (iteratedDerivWithin j f I) (ENNReal.ofReal p) (volume.restrict I)) ∧
    (∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ I → ψ 0=0 → ψ (2*R)=0 →
      (∫ x in 0..2*R, iteratedDerivWithin j f I x*derivWithin ψ I x) =
        -(∫ x in 0..2*R, iteratedDerivWithin (j+1) f I x*ψ x)) := by
  dsimp only
  let I := Icc 0 (2*R)
  let J := Icc 0 R
  let g := fun v : ℝ => v/2
  let f := d ∘ g
  have h2R : 0 < 2*R := by positivity
  have hg : ContDiffOn ℝ 1 g I := by fun_prop
  have hm : MapsTo g I J := fun _ hx => ⟨by dsimp [g]; linarith only [hx.1],by dsimp [g]; linarith only [hx.2]⟩
  have hf : ContDiffOn ℝ 3 f I := hd.comp (by fun_prop) hm
  have hgpos : ∀ x ∈ I, 0 < derivWithin g I x := by
    intro x hx
    have hh : HasDerivWithinAt g (1/2) I x := by
      simpa [g] using ((hasDerivAt_id x).div_const 2).hasDerivWithinAt
    rw [hh.derivWithin (uniqueDiffOn_Icc h2R x hx)]
    norm_num
  have heImage : (1/2:ℝ) • I=J := by
    dsimp [I,J]
    rw [LinearOrderedField.smul_Icc (by norm_num : (0:ℝ)<1/2)]
    congr 1 <;> ring
  have he (j : ℕ) : EqOn (iteratedDerivWithin j f I)
      (fun x => (1/2:ℝ)^j*iteratedDerivWithin j d J (g x)) I := by
    intro x hx
    have hh := c3D1_iterated_scale (f := d) (1/2) j hx
    rw [heImage] at hh
    simpa only [f,g,Function.comp_def,div_eq_mul_inv,one_div,one_mul,mul_comm] using hh
  have hsource1 : IntegrableOn (iteratedDerivWithin 4 d J) J := by
    have hh := hp 1 (by norm_num) (by norm_num)
    rw [ENNReal.ofReal_one,memLp_one_iff_integrable] at hh
    exact hh
  have h4p (p : ℝ) (hp0 : 0 < p) (hpmax : p < 23/9) :
      MemLp (iteratedDerivWithin 4 f I) (ENNReal.ofReal p) (volume.restrict I) := by
    have hc := h4Area_memLp_comp_of_pos_deriv h2R hg hgpos hp0
      (by simpa only [g,zero_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] using hsource1)
      (by simpa only [g,zero_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] using hp p hp0 hpmax)
    apply (hc.const_mul ((1/2:ℝ)^4)).ae_eq
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (he 4 hx).symm
  have hacg : AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 d J ∘ g) 0 (2*R) :=
    h4Area_ac_comp_of_pos_deriv h2R hg hgpos (by
      simpa only [g,zero_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] using hac)
  have hacf : AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f I) 0 (2*R) := by
    apply (hacg.const_mul ((1/2:ℝ)^3)).congr
    intro x hx
    rw [uIcc_of_le h2R.le] at hx
    exact (he 3 hx).symm
  refine ⟨hf,hacf,?_,h4Area_weak_H4_of_ac h2R hf hacf⟩
  intro j hj p hp0 hpmax
  by_cases hj4 : j=4
  · subst j
    exact h4p p hp0 hpmax
  · exact h4Area_memLp_of_continuousOn
      (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast (show j ≤ 3 by omega)) (uniqueDiffOn_Icc h2R))

end CriticalCollapse.Upg277
