module

public import CriticalCollapse.Proofs.Mgp282.WeakPrimitive
public import CriticalCollapse.Proofs.Mgp282.TransportBoundary
public import Mathlib.Topology.TietzeExtension

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set MeasureTheory
open scoped Topology

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L634–635): the sectionwise
integrated identity requires continuity only on the open flow domain.
Global continuous extensions are constructed on a compact neighborhood. -/
lemma weak_transport_integrated_on {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {g h : ℝ × ℝ → ℝ} (hg : ContinuousOn g U) (hh : ContinuousOn h U)
    (hw : ∀ τ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) τ → HasCompactSupport τ →
      tsupport τ ⊆ U → -(∫ q, g q * fderiv ℝ τ q (1,0)) = ∫ q, h q * τ q)
    {a b x : ℝ} (hab : a ≤ b) (hseg : ∀ s ∈ Icc a b, (s,x) ∈ U) :
    g (b,x) - g (a,x) = ∫ t in a..b, h (t,x) := by
  let S := (fun s : ℝ => (s,x)) '' Icc a b
  have hS : IsCompact S := isCompact_Icc.image (continuous_id.prodMk continuous_const)
  have hSU : S ⊆ U := by rintro q ⟨s,hs,rfl⟩; exact hseg s hs
  obtain ⟨δ,hδ,hδU⟩ := hS.exists_cthickening_subset_open hU hSU
  let K := Metric.cthickening δ S
  have hK : IsCompact K := hS.cthickening
  have hSK : S ⊆ interior K := (Metric.self_subset_thickening hδ S).trans
    (Metric.thickening_subset_interior_cthickening δ S)
  obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨fun p : K => g p, continuousOn_iff_continuous_domRestrict.mp (hg.mono hδU)⟩ : C(K,ℝ))
  obtain ⟨H,hH⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨fun p : K => h p, continuousOn_iff_continuous_domRestrict.mp (hh.mono hδU)⟩ : C(K,ℝ))
  have eG : EqOn G g K := fun q hq => congrArg (fun F : C(K,ℝ) => F ⟨q,hq⟩) hG
  have eH : EqOn H h K := fun q hq => congrArg (fun F : C(K,ℝ) => F ⟨q,hq⟩) hH
  have hw' : ∀ τ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) τ → HasCompactSupport τ →
      tsupport τ ⊆ interior K → -(∫ q, G q * fderiv ℝ τ q (1,0)) = ∫ q, H q * τ q := by
    intro τ hτ hs ht
    have he := hw τ hτ hs (ht.trans (interior_subset.trans hδU))
    have eL : (fun q => G q * fderiv ℝ τ q (1,0)) = fun q => g q * fderiv ℝ τ q (1,0) := by
      funext q
      by_cases hq : q ∈ K
      · rw [eG hq]
      · have hnot : q ∉ tsupport τ := fun he => hq (interior_subset (ht he))
        rw [fderiv_of_notMem_tsupport ℝ hnot]
        simp
    have eR : (fun q => H q * τ q) = fun q => h q * τ q := by
      funext q
      by_cases hq : q ∈ K
      · rw [eH hq]
      · rw [image_eq_zero_of_notMem_tsupport (fun he => hq (interior_subset (ht he)))]
        simp
    rw [eL,eR]
    exact he
  have he := weak_transport_integrated isOpen_interior G.continuous H.continuous hw' hab
    (fun s hs => hSK (mem_image_of_mem _ hs))
  rw [eG (interior_subset (hSK (mem_image_of_mem _ ⟨hab,le_rfl⟩))),
    eG (interior_subset (hSK (mem_image_of_mem _ ⟨le_rfl,hab⟩)))] at he
  rw [he]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hab] at hs
  exact eH (interior_subset (hSK (mem_image_of_mem _ hs)))

end CriticalCollapse.Mgp282

namespace CriticalCollapse.Mgp282
open Set MeasureTheory
open scoped Topology

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L635): the weak transport
solution has its prescribed classical derivative at every interior point. -/
lemma weak_transport_derivative_on {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {g h : ℝ × ℝ → ℝ} (hg : ContinuousOn g U) (hh : ContinuousOn h U)
    (hw : ∀ τ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) τ → HasCompactSupport τ →
      tsupport τ ⊆ U → -(∫ q, g q * fderiv ℝ τ q (1,0)) = ∫ q, h q * τ q)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun s => g (s,p.2)) (h p) p.1 := by
  have hsec : IsOpen {s : ℝ | (s,p.2) ∈ U} :=
    hU.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hsec p.1 hp
  let a := p.1 - δ / 2
  let b := p.1 + δ / 2
  have hab : a < b := by dsimp [a,b]; linarith
  have hmap : MapsTo (fun s => (s,p.2)) (Icc a b) U := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    apply abs_lt.mpr
    dsimp [a,b] at hs
    constructor <;> linarith [hs.1,hs.2]
  have hhc : ContinuousOn (fun s => h (s,p.2)) (Icc a b) :=
    hh.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have hid : ∀ s ∈ Icc a b, g (s,p.2) - g (a,p.2) = ∫ t in a..s, h (t,p.2) := by
    intro s hs
    exact weak_transport_integrated_on hU hg hh hw hs.1
      (fun t ht => hmap ⟨ht.1,ht.2.trans hs.2⟩)
  have hpI : p.1 ∈ Icc a b := by dsimp [a,b]; constructor <;> linarith
  have hd := transport_derivative_of_integrated hab hhc hid p.1 hpI
  exact hd.hasDerivAt (Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith))

end CriticalCollapse.Mgp282

namespace CriticalCollapse.Mgp282
open Set MeasureTheory
open scoped Topology

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L635): the transported jet
is classically C¹ on each open time section of the flow domain. -/
lemma weak_transport_contDiffOn_section {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {g h : ℝ × ℝ → ℝ} (hg : ContinuousOn g U) (hh : ContinuousOn h U)
    (hw : ∀ τ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) τ → HasCompactSupport τ →
      tsupport τ ⊆ U → -(∫ q, g q * fderiv ℝ τ q (1,0)) = ∫ q, h q * τ q)
    (x : ℝ) :
    ContDiffOn ℝ 1 (fun s => g (s,x)) {s : ℝ | (s,x) ∈ U} := by
  let I : Set ℝ := {s : ℝ | (s,x) ∈ U}
  have hI : IsOpen I := hU.preimage (continuous_id.prodMk continuous_const)
  have hd : ∀ s ∈ I, HasDerivAt (fun s => g (s,x)) (h (s,x)) s :=
    fun s hs => weak_transport_derivative_on hU hg hh hw hs
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin hI.uniqueDiffOn]
  refine ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hhI : ContinuousOn (fun s => h (s,x)) I :=
    hh.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => hs)
  rw [contDiffOn_zero]
  exact hhI.congr (fun s hs => (hd s hs).hasDerivWithinAt.derivWithin (hI.uniqueDiffOn s hs))

end CriticalCollapse.Mgp282
