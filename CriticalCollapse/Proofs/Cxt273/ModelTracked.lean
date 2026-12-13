module

public import CriticalCollapse.Proofs.Cxt273.InverseFourth
public import CriticalCollapse.Proofs.Cxt273.GaugeTools
public import CriticalCollapse.Proofs.GC3.C3xGC3
public import CriticalCollapse.Proofs.GAb1.Gauge

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull Loc4b ZClass Cext206
open scoped ENNReal

/-- Graph node C3-UPG#base, model gauge transfer: the actual inverse cone chart transports all three tracked
quantities to the closed model triangle. Its fourth Holder derivative
is proved from that of the forward chart, rather than added as an input. -/
theorem modelGauge_tracked {α a V : ℝ} {H g : ℝ → ℝ}
    {Ω r φ Ωm rm φm : ℝ × ℝ → ℝ}
    (hα : 1/2 < α ∧ α < 1) (ha : 0 < a) (hV : 0 < V)
    (hH : IsIncrDiffeoOn 4 H g (Icc 0 a) (Icc 0 V)) (hH0 : H 0 = 0)
    (hr : ∀ p ∈ centreTriangle 0 V, r (g p.1,g p.2) = rm p)
    (hφ : ∀ p ∈ centreTriangle 0 V, φ (g p.1,g p.2) = φm p)
    (hΩ : ∀ p ∈ centreTriangle 0 V, Ω (g p.1,g p.2) =
      Ωm p / (derivWithin g (Icc 0 V) p.1*derivWithin g (Icc 0 V) p.2))
    (hrC : ContDiffOn ℝ 4 r (centreTriangle 0 a))
    (hφC : ContDiffOn ℝ 3 φ (centreTriangle 0 a))
    (hΩC : ContDiffOn ℝ 3 Ω (centreTriangle 0 a))
    (hΩpos : ∀ p ∈ centreTriangle 0 a, 0 < Ω p)
    (hH4 : holderSemi1 (α-1/2) (Icc 0 a) (iteratedDerivWithin 4 H (Icc 0 a)) < ⊤)
    (hφ3 : c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT φ) < ⊤)
    (hr4 : c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT r) < ⊤)
    (hω3 : c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 a))
      (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤) :
    c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 V)) (pullbackRhoT φm) < ⊤ ∧
    c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 V)) (pullbackRhoT rm) < ⊤ ∧
    c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 V))
      (pullbackRhoT (fun p => Real.log (Ωm p))) < ⊤ := by
  have hg0 : g 0 = 0 := by simpa only [hH0] using hH.leftInvOn (show (0:ℝ) ∈ Icc 0 a from ⟨le_rfl,ha.le⟩)
  have hgV : g V = a := by
    have hfa : H a = V := by
      have hm := hH.mapsTo (show a ∈ Icc 0 a from ⟨ha.le,le_rfl⟩)
      by_contra hn
      have hlt : H a < V := lt_of_le_of_ne hm.2 hn
      have hgv := hH.mapsTo_inv (show V ∈ Icc 0 V from ⟨hV.le,le_rfl⟩)
      have hh := hH.strictMonoOn.monotoneOn hgv ⟨ha.le,le_rfl⟩ hgv.2
      rw [hH.rightInvOn ⟨hV.le,le_rfl⟩] at hh
      linarith
    simpa only [hfa] using hH.leftInvOn (show a ∈ Icc 0 a from ⟨ha.le,le_rfl⟩)
  have himage : centreTriangle 0 a = (fun p : ℝ × ℝ => (g p.1,g p.2)) '' centreTriangle 0 V := by
    symm
    have himg : g '' Icc (0:ℝ) V = Icc 0 a :=
      Subset.antisymm (image_subset_iff.mpr hH.mapsTo_inv) (fun y hy => ⟨H y,hH.mapsTo hy,hH.leftInvOn hy⟩)
    have hg : IsIncrDiffeoOn 4 g H (Icc 0 V) (g '' Icc 0 V) := by rw [himg]; exact hH.symm
    simpa only [hg0,hgV] using GAb1.diagonalImage_triangle hV hg
  have h3 : IsIncrDiffeoOn 3 g H (Icc 0 V) (Icc 0 a) :=
    ⟨hH.ordConnected',hH.ordConnected,hH.nontrivial',hH.mapsTo_inv,hH.mapsTo,
      hH.rightInvOn,hH.leftInvOn,hH.contDiffOn_inv.of_le (by norm_num),
      hH.contDiffOn.of_le (by norm_num),hH.symm.strictMonoOn⟩
  obtain ⟨c,_,hc⟩ := Gauge3.ctxGc_compact_slopes h3
  have hsub : centreTriangle 0 V ⊆ Icc 0 V ×ˢ Icc 0 V :=
    fun p hp => ⟨⟨hp.1,hp.2.1.trans hp.2.2⟩,⟨hp.1.trans hp.2.1,hp.2.2⟩⟩
  have hg4 := inverse_fourth_holder ha hV (show 0 ≤ α-1/2 ∧ α-1/2 ≤ 1 by constructor <;> linarith [hα.1,hα.2]) hH hH4
  have hscalar := GC3.c3xGC_clauseII (u₁ := 0) (ℓ := V) (c := c)
    (by simpa only [zero_add] using hH.symm) hg0
    (by simpa only [zero_add] using hc) hV
    (by simpa only [zero_add] using hsub) himage hφ hα.1 hα.2
    (by simpa only [zero_add] using third_lipschitz_of_contDiffOn_four hV hH.contDiffOn_inv) hφC hφ3
  have hgeometry := GC3.c3xGC_clauseIII (u₁ := 0) (ℓ := V) (c := c)
    (by simpa only [zero_add] using hH.symm) hg0
    (by simpa only [zero_add] using hc) hV
    (by simpa only [zero_add] using hsub) himage hr
    (by simpa only [zero_add] using hΩ) hα.1 hα.2
    (by simpa only [zero_add] using hg4) hrC hΩC hΩpos hr4 hω3
  exact ⟨hscalar,hgeometry⟩

end CriticalCollapse.Cxt273
