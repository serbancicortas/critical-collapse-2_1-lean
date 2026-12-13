module

public import CriticalCollapse.Proofs.EpsChainB.PowerChartSolution
public import CriticalCollapse.Proofs.EpsChainB.RadialJetRegularity

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set BdBondi

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
Bondi E4 calculus (source L.896): all finite radial jets depend only on
the values on their original physical domain. -/
theorem physicalRadialJets_congr {D : Set (ℝ × ℝ)} {r f g : ℝ × ℝ → ℝ}
    (h : EqOn f g D) (j : ℕ) :
    EqOn ((radial D r)^[j] f) ((radial D r)^[j] g) D := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro q hq
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact radial_congr ih hq

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
actual-domain Bondi E4 (RIIE1-CLOSE section 3, source L.896): every
available finite scalar radial jet is unchanged by the negative real
power chart. The statement compares the actual iterated frozen operators
on the source and image domains. Higher chain rules and regularity of
the iterated fields follow internally from source C^j regularity. -/
theorem negativePowerChart_radialJets {p : ℝ} {D : Set (ℝ × ℝ)}
    {r f : ℝ × ℝ → ℝ} (hp : 0 < p) (hD : ∀ q ∈ D, q.2 < 0)
    (hU : UniqueDiffOn ℝ D) (hv : ∀ q ∈ D, partialV D r q ≠ 0)
    (j : ℕ) (hr : ContDiffOn ℝ (j+1 : ℕ) r D)
    (hf : ContDiffOn ℝ j f D) :
    let E := (fun z : ℝ × ℝ => (z.1,negativePowerChart p z.2)) '' D
    let w := fun z : ℝ × ℝ => (z.1,negativePowerChart p⁻¹ z.2)
    ∀ q ∈ D,
      ((radial E (r ∘ w))^[j] (f ∘ w)) (q.1,negativePowerChart p q.2) =
        ((radial D r)^[j] f) q := by
  intro E w
  induction j generalizing f with
  | zero =>
    intro q hq
    simp only [Function.iterate_zero,id_eq,Function.comp_apply,w,
      negativePowerChart_inverse hp.ne' (hD q hq)]
  | succ j ih =>
    have hr' : ContDiffOn ℝ (j+1 : ℕ) r D :=
      hr.of_le (by exact_mod_cast (show j+1 ≤ j+1+1 by omega))
    have hrf : ContDiffOn ℝ j (radial D r f) D :=
      (Calc.contDiffOn_partialV hU hf).div (Calc.contDiffOn_partialV hU hr') hv
    have hfirst : EqOn (radial E (r ∘ w) (f ∘ w)) ((radial D r f) ∘ w) E := by
      rintro _ ⟨z,hz,rfl⟩
      simpa only [Function.comp_apply,w,negativePowerChart_inverse hp.ne' (hD z hz)] using
        negativePowerChart_radial hp hD hU hz
          (hr'.differentiableOn (by exact_mod_cast (show j+1 ≠ 0 by omega)) _ hz)
          (hf.differentiableOn (by exact_mod_cast (show j+1 ≠ 0 by omega)) _ hz)
    intro q hq
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    calc
      _ = ((radial E (r ∘ w))^[j] ((radial D r f) ∘ w))
          (q.1,negativePowerChart p q.2) :=
        physicalRadialJets_congr hfirst j (mem_image_of_mem _ hq)
      _ = _ := ih hr' hrf q hq

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
qualitative E4 for the primitive source solution (RIIE1-CLOSE E1/E4):
orders zero through three agree on the actual power-chart image. The
only solution premise is the complete frozen classical carrier. -/
theorem solution_scalarRadialJets_powerChart {p Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hp : 0 < p) (hD : ∀ q ∈ D, q.2 < 0)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hv : ∀ q ∈ D, 0 < partialV D r q) :
    let E := (fun z : ℝ × ℝ => (z.1,negativePowerChart p z.2)) '' D
    let w := fun z : ℝ × ℝ => (z.1,negativePowerChart p⁻¹ z.2)
    ∀ j : ℕ, j ≤ 3 → ∀ q ∈ D,
      ((radial E (r ∘ w))^[j] (φ ∘ w)) (q.1,negativePowerChart p q.2) =
        ((radial D r)^[j] φ) q := by
  intro E w j hj
  exact negativePowerChart_radialJets hp hD hs.2.1 (fun q hq => (hv q hq).ne') j
    (hs.2.2.2.1.of_le (by exact_mod_cast (show j+1 ≤ 3+1 by omega)))
    (hs.2.2.2.2.1.of_le (by exact_mod_cast hj))

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
Bondi E4 (RIIE1-CLOSE section 3): gamma, gammabar and the incoming
scalar derivative agree at the same physical point in the actual source
and power-chart image. The lapse is transformed by its exact Jacobian;
no field-transfer identity is assumed. -/
theorem solution_bondiFields_powerChart {p Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hp : 0 < p) (hD : ∀ q ∈ D, q.2 < 0)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) :
    let E := (fun z : ℝ × ℝ => (z.1,negativePowerChart p z.2)) '' D
    let w := fun z : ℝ × ℝ => (z.1,negativePowerChart p⁻¹ z.2)
    let Ω' := fun z => Ω (w z)/(p*(-(w z).2)^(p-1))
    ∀ q ∈ D,
      Gt36.bondiGamma E Ω' (r ∘ w) (q.1,negativePowerChart p q.2) =
        Gt36.bondiGamma D Ω r q ∧
      Gt36.bondiGammabar E (r ∘ w) (q.1,negativePowerChart p q.2) =
        Gt36.bondiGammabar D r q ∧
      partialU E (φ ∘ w) (q.1,negativePowerChart p q.2) = partialU D φ q := by
  intro E w Ω' q hq
  have hr := negativePowerChart_partials hp hD hs.2.1 hq
    (hs.2.2.2.1.differentiableOn (by norm_num) _ hq)
  have hf := negativePowerChart_partials hp hD hs.2.1 hq
    (hs.2.2.2.2.1.differentiableOn (by norm_num) _ hq)
  have hJ : p*(-q.2)^(p-1) ≠ 0 :=
    (mul_pos hp (Real.rpow_pos_of_pos (neg_pos.mpr (hD q hq)) _)).ne'
  refine ⟨?_,?_,hf.1⟩
  · unfold Gt36.bondiGamma
    rw [hr.2]
    simp only [Ω',w,negativePowerChart_inverse hp.ne' (hD q hq),Prod.eta]
    rw [div_eq_mul_inv (Ω q) (p*(-q.2)^(p-1)),
      mul_comm (Ω q) (p*(-q.2)^(p-1))⁻¹]
    exact mul_div_mul_left _ _ (inv_ne_zero hJ)
  · unfold Gt36.bondiGammabar
    rw [hr.1]

end CriticalCollapse.EpsChainB
