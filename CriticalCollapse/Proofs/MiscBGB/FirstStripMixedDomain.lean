module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripDomain
public import CriticalCollapse.Proofs.MiscBGB.CurveInclusion
public import CriticalCollapse.Proofs.LocRi191.Continuation
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set NCData LocRi191 Elem GammaCe

private theorem firstStrip_curve_mono {c Λ eps u v : ℝ} (huv : u ≤ v) (hv : v ≤ 0) :
    vCurveEps c Λ eps u ≤ vCurveEps c Λ eps v := by
  have habs : |v| ≤ |u| := by
    rw [abs_of_nonpos hv,abs_of_nonpos (huv.trans hv)]
    exact neg_le_neg huv
  have hpow := Real.rpow_le_rpow (abs_nonneg v) habs
    (show 0 ≤ 1 + alphaEps c eps / (cEps c eps)^2 by
      unfold alphaEps
      positivity)
  have hcoeff : -Real.rpow 4 (zEps c eps) * Real.rpow |Λ| (1/(cEps c eps)^2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (abs_nonneg Λ) _)
  exact mul_le_mul_of_nonpos_left hpow hcoeff

/-- IIF-R, II-F-CLOSE §2.1: the physical domain of the Region I and
first-strip solution is the mixed backward domain with top coordinate
given by the intersection of the matching curve and terminal cone.
This holds on all three closed edges and on the matching curve. -/
theorem firstStrip_rawDomain_eq_mixed {uIn uE c Λ eps : ℝ} (huE : uE ≤ 0)
    (hOrder : ∀ u ∈ Icc uIn uE, u ≤ vCurveEps c Λ eps u) :
    let b := vCurveEps c Λ eps uE
    let T := {p : ℝ × ℝ | p.1 ∈ Icc uIn uE ∧ vCurveEps c Λ eps p.1 ≤ p.2 ∧ p.2 ≤ b}
    regionIEps uIn uE c Λ eps ∪ T = Geom.kM uIn uE b := by
  intro b T
  ext p
  constructor
  · rintro (hp | hp)
    · exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (firstStrip_curve_mono hp.2.1 huE)⟩
    · exact ⟨hp.1.1,hp.1.2,(hOrder p.1 hp.1).trans hp.2.1,hp.2.2⟩
  · intro hp
    rcases le_total p.2 (vCurveEps c Λ eps p.1) with h | h
    · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,h⟩
    · exact Or.inr ⟨⟨hp.1,hp.2.1⟩,h,hp.2.2.2⟩

/-- IIF-R source geometry (II-F-CLOSE §2.1): the actual admissible
source family has the mixed backward domain uniformly. The ordering of
the matching curve above the centre follows from the background curve
inclusion, with both cutoffs fixed before the cone and epsilon. -/
theorem firstStrip_rawDomain_uniform_eq_mixed {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U E : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < E ∧ E ≤ 1/16 ∧
      ∀ uIn ∈ Ico (-U) 0, ∀ eps, 0 < eps → eps ≤ E →
        let c := b0c n
        let uE := Elem.uEps eps
        let b := vCurveEps c Λ eps uE
        let T := {p : ℝ × ℝ | p.1 ∈ Icc uIn uE ∧ vCurveEps c Λ eps p.1 ≤ p.2 ∧ p.2 ≤ b}
        regionIEps uIn uE c Λ eps ∪ T = Geom.kM uIn uE b := by
  obtain ⟨U,hU,hU1,E,hE,hE16,hCurve⟩ := bgStrip_curve_inclusion hn (b0Par_c_sq n hn) hΛ
  refine ⟨U,E,hU,hU1,hE,hE16,?_⟩
  intro uIn hu eps he heE c uE b T
  have hAbs : |uIn| ≤ U := by
    rw [abs_of_neg hu.2]
    linarith only [hu.1]
  exact firstStrip_rawDomain_eq_mixed (Elem.uEps_neg he).le
    (fun u hu => (hCurve eps uIn u he heE hAbs hu).2.2.1)

private def mixedDevelopmentTwo {k : ℕ} {Λ : ℝ} {K A G : Set (ℝ × ℝ)}
    {f : ℝ → ℝ} {O r phi : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ K A G f O r phi) :
    BackwardDevelopment 2 Λ K A G f O r phi where
  domain := d.domain
  lapse := d.lapse
  radius := d.radius
  scalar := d.scalar
  sub := d.sub
  relativeOpen := d.relativeOpen
  past := d.past
  contains := d.contains
  solution := gtContU_solution_two d.solution
  data := d.data
  positive := d.positive
  centre := d.centre

/-- IIF-R source identification (II-F-CLOSE §3.1 and GT-CONT-U).
Two backward developments in the original mixed gauge agree throughout
the closed Region I whenever both cover it and carry the same prescribed
centre and cone data. This identifies all three physical fields at once. -/
theorem firstStrip_regionI_eq_of_common_mixed_data {k l : ℕ} {uIn uE c Λ eps : ℝ}
    (hΛ : Λ < 0) {f : ℝ → ℝ} {O r phi : ℝ × ℝ → ℝ} :
    let b := vCurveEps c Λ eps uE
    let Q := regionIEps uIn uE c Λ eps
    ∀ (d : BackwardDevelopment k Λ (Geom.kM uIn uE b) (Geom.dataM uIn uE b)
        centerLine f O r phi)
      (e : BackwardDevelopment l Λ (Geom.kM uIn uE b) (Geom.dataM uIn uE b)
        centerLine f O r phi),
      Q ⊆ d.domain → Q ⊆ e.domain →
      EqOn d.lapse e.lapse Q ∧ EqOn d.radius e.radius Q ∧ EqOn d.scalar e.scalar Q := by
  intro b Q d e hd he
  let d₂ := mixedDevelopmentTwo d
  let e₂ := mixedDevelopmentTwo e
  obtain ⟨hO,hr,hphi⟩ := (gtContU_mixed_of_nonempty hΛ d₂).1 d₂ e₂
  have hsub : Q ⊆ d.domain ∩ e.domain := fun _ hp => ⟨hd hp,he hp⟩
  exact ⟨hO.mono hsub,hr.mono hsub,hphi.mono hsub⟩

/-- IIF-R source data identification (II-F-CLOSE §3.1 and manuscript
L.2311–2317, L.2342–2345). Two source solutions built over the same
background cone traces have the same perturbed physical cone traces.
In particular the squared lapse equality follows from the landed
Raychaudhuri formula. The two derivative domains may differ. -/
theorem firstStrip_cone_eq_of_common_background {a b eps Λ : ℝ}
    (d e : NonCollapsingSolutionData a b eps Λ)
    (hO : ∀ x ∈ Icc a b, d.OmegaSq (a,x) = e.OmegaSq (a,x))
    (hr : ∀ x ∈ Icc a b, d.radius (a,x) = e.radius (a,x))
    (hphi : ∀ x ∈ Icc a b, d.phi (a,x) = e.phi (a,x)) :
    ∀ x ∈ Icc a b,
      d.OmegaEpsSq (a,x) = e.OmegaEpsSq (a,x) ∧
      d.radiusEps (a,x) = e.radiusEps (a,x) ∧ d.phiEps (a,x) = e.phiEps (a,x) := by
  intro x hx
  have hrV : partialV e.domain e.radius (a,x) = partialV d.domain d.radius (a,x) := by
    have h := partialV_eq_of_scaled_cone_data (c := 1) d.hab d.cone e.cone
      (d.solution.2.2.2.1.differentiableOn (by norm_num))
      (e.solution.2.2.2.1.differentiableOn (by norm_num))
      (fun y hy => (hr y hy).symm.trans (one_mul _).symm) hx
    exact h.trans (one_mul _)
  have hV := d.dRadius_eq hx
  have heV := e.dRadius_eq hx
  have hv : 0 < partialV d.domain d.radius (a,x) := d.dRadius_pos x hx
  have hlog := gammaFormulaOnCEps_of_solutionData d hx
  have helog := gammaFormulaOnCEps_of_solutionData e hx
  rw [hV,hO x hx] at hlog
  rw [heV,hrV] at helog
  have hquot := Real.log_injOn_pos
    (show d.OmegaEpsSq (a,x) / partialV d.domain d.radius (a,x) ∈ Ioi 0 from
      div_pos (d.solutionEps.2.2.2.2.2.1 _ (d.coneEps x hx)) hv)
    (show e.OmegaEpsSq (a,x) / partialV d.domain d.radius (a,x) ∈ Ioi 0 from
      div_pos (e.solutionEps.2.2.2.2.2.1 _ (e.coneEps x hx)) hv)
    (hlog.trans helog.symm)
  refine ⟨(div_left_inj' hv.ne').mp hquot,?_,?_⟩
  · rw [d.radius_data x hx,e.radius_data x hx,hr x hx]
  · rw [d.scalar_data x hx,e.scalar_data x hx,hphi x hx]

end CriticalCollapse.MiscBGB
