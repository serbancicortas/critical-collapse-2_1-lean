module

public import CriticalCollapse.Proofs.P66ExtA.Corner

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set
set_option autoImplicit false

/-- Graph node P66-CORNER (P66-CLOSE §4.2, C1–C3): the complete
analytic corner argument for two actual closed-strip solutions that
attain the same smooth outgoing datum across zero. Corner jets are
derived from attained data, and ingoing jet agreement is derived from
the landed PDE transport theorem. The exterior class k may be either
2 or 3; no class-3 exterior solution is assumed for the k=2 instance.
This is an analytic helper, with actual STRIP2-G and exterior-existence
instantiations still required by the full graph-node application. -/
theorem p66Corner_of_matched_closed_solutions
    {k : ℕ} (hk : k ≤ 3) {a b lo W Λ C β : ℝ}
    (hab : a < b) (hlo : lo < 0) (hW : 0 < W) (hC : 0 ≤ C)
    {Ωs rs φs Ωe re φe : ℝ × ℝ → ℝ} {dφ dω dr : ℝ → ℝ}
    (hStrip : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc lo 0) Ωs rs φs)
    (hExterior : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 W) Ωe re φe)
    (hStripRadius : ∀ p ∈ Icc a b ×ˢ Icc lo 0, 0 < rs p)
    (hExteriorRadius : ∀ p ∈ Icc a b ×ˢ Icc 0 W, 0 < re p)
    (hTrace : ∀ u ∈ Icc a b,
      Ωs (u,0) = Ωe (u,0) ∧ rs (u,0) = re (u,0) ∧ φs (u,0) = φe (u,0))
    (hDatumφ : ContDiffOn ℝ 3 dφ (Icc lo W))
    (hDatumω : ContDiffOn ℝ 3 dω (Icc lo W))
    (hDatumr : ContDiffOn ℝ 4 dr (Icc lo W))
    (hStripData : ∀ w ∈ Icc lo 0,
      φs (b,w) = dφ w ∧ Real.log (Ωs (b,w)) = dω w ∧ rs (b,w) = dr w)
    (hExteriorData : ∀ w ∈ Icc 0 W,
      φe (b,w) = dφ w ∧ Real.log (Ωe (b,w)) = dω w ∧ re (b,w) = dr w)
    (hThird : ∀ w ∈ Icc 0 W,
      |iteratedDerivWithin 3 dφ (Icc 0 W) w| ≤ C*|b|^(3*β)) :
    let S := Icc a b ×ˢ Icc lo 0
    let E := Icc a b ×ˢ Icc 0 W
    (∀ j ≤ 3, ((partialV S)^[j] φs) (b,0) =
      iteratedDerivWithin j dφ (Icc 0 W) 0) ∧
    (∀ j ≤ 3, ((partialV S)^[j] (fun p => Real.log (Ωs p))) (b,0) =
      iteratedDerivWithin j dω (Icc 0 W) 0) ∧
    (∀ j ≤ 4, ((partialV S)^[j] rs) (b,0) =
      iteratedDerivWithin j dr (Icc 0 W) 0) ∧
    (∀ u ∈ Icc a b,
      (∀ j ≤ k, ((partialV E)^[j] φe) (u,0) = ((partialV S)^[j] φs) (u,0)) ∧
      (∀ j ≤ k, ((partialV E)^[j] (fun p => Real.log (Ωe p))) (u,0) =
        ((partialV S)^[j] (fun p => Real.log (Ωs p))) (u,0)) ∧
      (∀ j ≤ k+1, ((partialV E)^[j] re) (u,0) = ((partialV S)^[j] rs) (u,0))) ∧
    (let ψ := exteriorPsi (fun w => φe (b,w))
      (fun j => ((partialV S)^[j] φs) (b,0))
    ∀ w ∈ Icc 0 W,
      |ψ w| ≤ C*w^3*|b|^(3*β) ∧
      |derivWithin ψ (Icc 0 W) w| ≤ C*w^2*|b|^(3*β) ∧
      |iteratedDerivWithin 2 ψ (Icc 0 W) w| ≤ C*w*|b|^(3*β)) := by
  let S := Icc a b ×ˢ Icc lo 0
  let E := Icc a b ×ˢ Icc 0 W
  have hφ := corner_traceJets hab hlo hW hStrip.2.2.2.2.1 hDatumφ
    (fun w hw => (hStripData w hw).1)
  have hωS : ContDiffOn ℝ 3 (fun p => Real.log (Ωs p)) S :=
    hStrip.2.2.1.log (fun p hp => (hStrip.2.2.2.2.2.1 p hp).ne')
  have hω := corner_traceJets hab hlo hW hωS hDatumω
    (fun w hw => (hStripData w hw).2.1)
  have hr := corner_traceJets hab hlo hW hStrip.2.2.2.1 hDatumr
    (fun w hw => (hStripData w hw).2.2)
  have hStripK : IsDoubleNullSolution k Λ S Ωs rs φs :=
    ⟨hExterior.1,hStrip.2.1,
      hStrip.2.2.1.of_le (by exact_mod_cast hk),
      hStrip.2.2.2.1.of_le (by exact_mod_cast (show k+1 ≤ 4 by omega)),
      hStrip.2.2.2.2.1.of_le (by exact_mod_cast hk),
      hStrip.2.2.2.2.2.1,hStrip.2.2.2.2.2.2⟩
  let N : Bnc04b.AuxiliaryJetInterface k Λ := {
    a := a, b := b, x0 := 0, J := Icc lo 0, K := Icc 0 W,
    ab := hab, ordJ := ordConnected_Icc, ordK := ordConnected_Icc,
    nontrivJ := ⟨lo,left_mem_Icc.mpr hlo.le,0,right_mem_Icc.mpr hlo.le,hlo.ne⟩,
    nontrivK := ⟨0,left_mem_Icc.mpr hW.le,W,right_mem_Icc.mpr hW.le,hW.ne⟩,
    memJ := right_mem_Icc.mpr hlo.le, memK := left_mem_Icc.mpr hW.le,
    left := ⟨Ωs,rs,φs,hStripK,hStripRadius⟩,
    right := ⟨Ωe,re,φe,hExterior,hExteriorRadius⟩,
    lapse := fun u hu => (hTrace u hu).1,
    radius := fun u hu => (hTrace u hu).2.1,
    scalar := fun u hu => (hTrace u hu).2.2 }
  have hT := uniqueDiffOn_Icc hW
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have h0 : (0 : ℝ) ∈ Icc 0 W := left_mem_Icc.mpr hW.le
  have jet {m j : ℕ} {F : ℝ × ℝ → ℝ} {d : ℝ → ℝ}
      (hF : ContDiffOn ℝ m F E) (hd : ∀ w ∈ Icc 0 W, F (b,w) = d w)
      (hj : j ≤ m) : ((partialV E)^[j] F) (b,0) =
        iteratedDerivWithin j d (Icc 0 W) 0 := by
    rw [GGGou2.iterate_partialV_edge hT hExterior.2.1 hb j
      (hF.of_le (by exact_mod_cast hj)) 0 h0,
      iteratedDerivWithin_congr hd h0]
  have heφ (j : ℕ) (hj : j ≤ k) :
      ((partialV E)^[j] φe) (b,0) = iteratedDerivWithin j dφ (Icc 0 W) 0 :=
    jet hExterior.2.2.2.2.1 (fun w hw => (hExteriorData w hw).1) hj
  have hωE : ContDiffOn ℝ k (fun p => Real.log (Ωe p)) E :=
    hExterior.2.2.1.log (fun p hp => (hExterior.2.2.2.2.2.1 p hp).ne')
  have heω (j : ℕ) (hj : j ≤ k) :
      ((partialV E)^[j] (fun p => Real.log (Ωe p))) (b,0) =
        iteratedDerivWithin j dω (Icc 0 W) 0 :=
    jet hωE (fun w hw => (hExteriorData w hw).2.1) hj
  have her : partialV E re (b,0) = iteratedDerivWithin 1 dr (Icc 0 W) 0 := by
    simpa only [Function.iterate_one] using
      jet hExterior.2.2.2.1 (fun w hw => (hExteriorData w hw).2.2) (by omega : 1 ≤ k+1)
  have hTransport := corner_transportJets N
    (fun j hj => (hφ j (hj.trans hk)).trans (heφ j hj).symm)
    (fun j hj => (hω j (hj.trans hk)).trans (heω j hj).symm)
    (by simpa only [Function.iterate_one] using (hr 1 (by omega)).trans her.symm)
  have hRem := renormalizedPsiEps_fromClosedStrip hab hlo hW hC
    hStrip.2.2.2.2.1 hDatumφ (fun w hw => (hStripData w hw).1) hThird
  refine ⟨hφ,hω,hr,?_,?_⟩
  · intro u hu
    obtain ⟨hrT,hωT,hφT⟩ := hTransport u hu
    exact ⟨fun j hj => (hφT j hj).symm,fun j hj => (hωT j hj).symm,
      fun j hj => (hrT j hj).symm⟩
  · have heq : EqOn
        (exteriorPsi (fun w => φe (b,w)) (fun j => ((partialV S)^[j] φs) (b,0)))
        (exteriorPsi dφ (fun j => ((partialV S)^[j] φs) (b,0))) (Icc 0 W) := by
      intro w hw
      simp only [exteriorPsi,(hExteriorData w hw).1]
    dsimp only
    intro w hw
    rw [heq hw,derivWithin_congr heq (heq hw),iteratedDerivWithin_congr heq hw]
    exact hRem w hw

end CriticalCollapse.P66ExtA
