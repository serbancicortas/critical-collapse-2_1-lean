module

public import CriticalCollapse.Proofs.RiBoot.Transport

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Filter
open scoped Topology

/-- Graph node RIE-HU (RIEOPEN-CLOSE T2v; §2):
away from the centre, the transport equation itself differentiates its
first jet. No second derivative of Y is assumed. -/
theorem centreTransport_jet_derivative
    {rho P Y Z H : ℝ → ℝ} {a b x Pv Hv : ℝ}
    (hx : x ∈ Ioo a b) (hr : 0 < rho x)
    (hd : HasDerivAt rho (P x) x) (hp : HasDerivAt P Pv x)
    (hy : HasDerivAt Y (Z x) x) (hh : HasDerivAt H Hv x)
    (heq : ∀ t ∈ Ioo a b, 2*rho t*Z t+P t*Y t = H t) :
    HasDerivAt Z ((Hv-Pv*Y x-3*P x*Z x)/(2*rho x)) x := by
  have hne : 2*rho x ≠ 0 := by positivity
  have hquot := (hh.sub (hp.mul hy)).div (hd.const_mul 2) hne
  have hnear : Z =ᶠ[𝓝 x] (fun t => (H t-P t*Y t)/(2*rho t)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2,hd.continuousAt.eventually_ne hr.ne'] with t ht hrt
    apply (eq_div_iff (mul_ne_zero (by norm_num) hrt)).2
    nlinarith only [heq t ht]
  have h := hquot.congr_of_eventuallyEq hnear
  convert h using 1
  simp only [Pi.sub_apply,Pi.mul_apply]
  rw [show H x = 2*rho x*Z x+P x*Y x from (heq x hx).symm]
  field_simp [hr.ne']
  ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE T2v/TL, U4): centre transport
of the first jet follows from finite first-order data and its continuous
centre/seam trace. Differentiability of the transported jet is proved,
so this lemma imposes no fourth scalar derivative premise. -/
theorem centreTransport_firstJet_bound
    {rho P Pv Y Z H Hv : ℝ → ℝ} {a b seam M : ℝ}
    (hab : a < b) (hseam : seam ∈ Icc a b)
    (hrc : ContinuousOn rho (Icc a b)) (hr0 : rho a = 0)
    (hrd : ∀ t ∈ Ioo a b, HasDerivAt rho (P t) t)
    (hp : ∀ t ∈ Ioo a b, 1/4 ≤ P t)
    (hy : ∀ t ∈ Ioo a b, HasDerivAt Y (Z t) t)
    (hpd : ∀ t ∈ Ioo a b, t ≠ seam → HasDerivAt P (Pv t) t)
    (hhd : ∀ t ∈ Ioo a b, t ≠ seam → HasDerivAt H (Hv t) t)
    (heq : ∀ t ∈ Ioo a b, 2*rho t*Z t+P t*Y t = H t)
    (hzc : ContinuousOn Z (Icc a b))
    (hbound : ∀ t ∈ Icc a b, |Hv t-Pv t*Y t| ≤ M) :
    |Z b| ≤ (4/3 : ℝ)*M := by
  have hpositive := RiBoot.rieTL_rhoPositive hrc hr0 hrd
    (fun t ht => by linarith only [hp t ht])
  have hjet (t : ℝ) (ht : t ∈ Ioo a b) (hts : t ≠ seam) :=
    centreTransport_jet_derivative ht (hpositive t ⟨ht.1,ht.2.le⟩)
      (hrd t ht) (hpd t ht hts) (hy t ht) (hhd t ht hts) heq
  apply RiBoot.rieTL_bound hab hseam (Or.inr rfl) hrc hr0 hrd hp hzc
    (fun t ht hts => (hjet t ht hts).differentiableAt) _ hbound
  intro t ht hts
  rw [(hjet t ht hts).deriv]
  have hn : 2*rho t ≠ 0 := by
    have hh := hpositive t ⟨ht.1,ht.2.le⟩
    positivity
  have hrn : rho t ≠ 0 := (hpositive t ⟨ht.1,ht.2.le⟩).ne'
  field_simp [hrn]
  ring

end CriticalCollapse.RiEps
