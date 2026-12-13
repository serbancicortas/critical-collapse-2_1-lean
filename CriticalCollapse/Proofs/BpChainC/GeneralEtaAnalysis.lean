module

public import CriticalCollapse.Proofs.BpChainC.EtaDeltaAnalysis

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology Model2

/-- BP-INST#eta-delta-estimates (L.758-760), normalization algebra.
The exact curve identity turns the integrated theta bound into the source
negative power of |u|, without changing any constant. -/
theorem bpInst_eta_lower_algebra {p : ℕ} {L c1 F v u gamma eb rd md : ℝ}
    (hL : 0 < L) (hc : 0 ≤ c1) (hv : 0 ≤ v) (hu : u < 0)
    (hg : 0 < gamma) (heb : 0 ≤ eb) (hr : 0 < rd) (hru : rd ≤ |u|)
    (hid : F * |u| ^ (1 / (5*p) : ℝ) = v * |u| * gamma)
    (hmd : c1 * F * eb / (6 * gamma) ≤ md) :
    (c1 / (6 * L)) * v * eb * |u| ^ (-1 - 1 / (5*p) : ℝ) ≤ md / (L * rd^2) := by
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hq : 0 < |u| ^ (1 / (5*p) : ℝ) := Real.rpow_pos_of_pos hU _
  have hF : F = v * |u| * gamma / |u| ^ (1 / (5*p) : ℝ) :=
    (eq_div_iff hq.ne').mpr hid
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hpow : |u| ^ (-1 - 1 / (5*p) : ℝ) = |u|⁻¹ * (|u| ^ (1 / (5*p) : ℝ))⁻¹ := by
    rw [show (-1 - 1 / (5*p) : ℝ) = -1 + (-(1 / (5*p))) by ring,
      Real.rpow_add hU, Real.rpow_neg_one, Real.rpow_neg (abs_nonneg u)]
  have hden : L * rd^2 ≤ L * u^2 := by
    have := sq_le_sq₀ hr.le (abs_nonneg u) |>.mpr hru
    rw [sq_abs] at this
    exact mul_le_mul_of_nonneg_left this hL.le
  calc
    _ = (c1 * F * eb / (6 * gamma)) / (L * u^2) := by
      rw [hpow, hF, abs_of_neg hu]
      field_simp
    _ ≤ (c1 * F * eb / (6 * gamma)) / (L * rd^2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ ≤ _ := div_le_div_of_nonneg_right hmd (by positivity)

/-- BP-INST#eta-delta-estimates,:
all actual vertical integrations and normalizations on a source segment,
every integer p. This intrinsic analytic helper derives both mass equations and strict
radius-increment positivity. Its geometry, trace and theta-energy inputs
must still be instantiated from complete graph predecessors. -/
theorem bpInst_eta_delta_on_segment {p : ℕ} {L u u0 v b gamma0 lam c1 : ℝ}
    {D : Set (ℝ × ℝ)} {O r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 (-L) D O r φ)
    (hL : 0 < L) (hu : u < 0) (hu0 : u0 < 0) (hv : 0 < v)
    (hg0 : 0 < gamma0) (hc : 0 ≤ c1)
    (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hpi : ∀ t ∈ Icc 0 v, (u,t) ∈ closure (interior D))
    (hrnorm : r (u,0)=|u|/2) (hdunorm : partialU D r (u,0) = -1/2)
    (hgeom : ∀ t ∈ Icc 0 v,
      (|u|/2 ≤ r (u,t) ∧ r (u,t) ≤ |u|) ∧
      renormLapse D O r (u,t) ≤ 2*gamma0 ∧
      (1/2 : ℝ) ≤ |partialU D r (u,t)| ∧
      Real.exp (-b)/6 ≤ partialV D r (u,t) ∧ partialV D r (u,t) ≤ 10*Real.exp (-b))
    (hdecay : Real.exp (-b) ≤ (u/u0)^2)
    (hid : |lam| *v^p = Real.exp (-b)*|u|^(1/2-1/(10*p) : ℝ)*Real.sqrt gamma0)
    (htheta : c1*lam^2*v^(2*p+1)*Real.exp (2*b) ≤
      ∫ t in (0 : ℝ)..v, (renormDvPhi D r φ (u,t))^2) :
    let m := hawkingMass (-L) D O r
    let eta := (m (u,v)-m (u,0))/(L*r (u,v)^2)
    let delta := r (u,v)/r (u,0)-1
    partialV D m (u,v) = 4*|partialU D r (u,v)| * (renormLapse D O r (u,v))⁻¹ *
      (renormDvPhi D r φ (u,v))^2 * partialV D r (u,v) ∧
    (renormDvPhi D r φ (u,v))^2 * Real.exp (-b)/(6*gamma0) ≤ partialV D m (u,v) ∧
    (c1/(6*L))*v*Real.exp (-b)*|u|^(-1-1/(5*p) : ℝ) ≤ eta ∧
    0 < delta ∧ delta ≤ 20*v*Real.exp (-b)*|u|⁻¹ ∧
    20*v*Real.exp (-b)*|u|⁻¹ ≤ 20*v*|u|/u0^2 := by
  dsimp only
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hr : ∀ t ∈ Icc 0 v, 0 < r (u,t) := fun t ht =>
    (half_pos hU).trans_le (hgeom t ht).1.1
  have hdv : ∀ t ∈ Icc 0 v, 0 < partialV D r (u,t) := fun t ht =>
    (div_pos (Real.exp_pos _) (by norm_num : (0 : ℝ) < 6)).trans_le (hgeom t ht).2.2.2.1
  have hdu : ∀ t ∈ Icc 0 v, partialU D r (u,t) ≤ -1/2 := by
    intro t ht
    apply bpPert_du_negative (BpChainA.solution_two_of_three hs) hL.le ht.1
      (fun s hs => hseg s ⟨hs.1,hs.2.trans ht.2⟩)
      (fun s hs => hpi s ⟨hs.1,hs.2.trans ht.2⟩)
      (fun s hs => (hr s ⟨hs.1,hs.2.trans ht.2⟩).le)
      (fun s hs => hdv s ⟨hs.1,hs.2.trans ht.2⟩) hdunorm
  have hend : v ∈ Icc 0 v := ⟨hv.le,le_rfl⟩
  have hflux := bpInst_mass_flux_identity (BpChainA.solution_two_of_three hs)
    (hseg v hend) (hpi v hend) (hr v hend).le (hdv v hend).ne'
    ((hdu v hend).trans (by norm_num))
  have hgp : 0 < renormLapse D O r (u,v) :=
    div_pos (hs.2.2.2.2.2.1 _ (hseg v hend)) (hdv v hend)
  have hfluxlower := bpInst_mass_flux_bound hg0 hgp (Real.exp_pos (-b)).le
    (hgeom v hend).2.2.1 (hgeom v hend).2.1 (hgeom v hend).2.2.2.1 hflux
  have hmass := bpInst_mass_flux_integrated hs hv.le hg0 hseg hpi
    (fun t ht => (hr t ht).le)
    (fun t ht => ⟨(hdu t ht).trans (by norm_num),(hgeom t ht).2.2.1⟩)
    (fun t ht => ⟨hdv t ht,(hgeom t ht).2.2.2.1⟩)
    (fun t ht => (hgeom t ht).2.1)
  have hmasslower : c1*(lam^2*v^(2*p+1)*Real.exp (2*b))*Real.exp (-b)/(6*gamma0) ≤
      hawkingMass (-L) D O r (u,v)-hawkingMass (-L) D O r (u,0) := by
    have hm := mul_le_mul_of_nonneg_left htheta
      (show 0 ≤ Real.exp (-b)/(6*gamma0) by positivity)
    apply le_trans _ hmass
    convert hm using 1 <;> ring
  have hcurve : (lam^2*v^(2*p+1)*Real.exp (2*b))*|u|^(1/(5*p) : ℝ)=v*|u| *gamma0 :=
    curve_energy_identity hu hg0.le hid
  have heta := bpInst_eta_lower_algebra hL hc hv.le hu hg0 (Real.exp_pos (-b)).le
    (hr v hend) (hgeom v hend).1.2 hcurve hmasslower
  have hinc := bpInst_radius_increment hs hv hseg
    (fun t ht => ⟨hdv t ht,(hgeom t ht).2.2.2.2⟩)
  have hdelta : 0 < r (u,v)/r (u,0)-1 := by
    apply (sub_pos.mpr ?_)
    apply (lt_div_iff₀ (hr 0 ⟨le_rfl,hv.le⟩)).mpr
    nlinarith [hinc.1]
  have hupper := bpInst_delta_upper_algebra hu (hrnorm ▸ hinc.2)
  have hfinal : 20*v*Real.exp (-b)*|u|⁻¹ ≤ 20*v*|u|/u0^2 := by
    have hh := mul_le_mul_of_nonneg_right hdecay (show 0 ≤ 20*v*|u|⁻¹ by positivity)
    have he : (u/u0)^2*(20*v*|u|⁻¹)=20*v*|u|/u0^2 := by
      rw [div_pow,← sq_abs u]
      field_simp
    rw [he] at hh
    convert hh using 1 <;> ring
  exact ⟨hflux,hfluxlower,heta,hdelta,by simpa only [hrnorm] using hupper,hfinal⟩

end CriticalCollapse.BpChainC.General
