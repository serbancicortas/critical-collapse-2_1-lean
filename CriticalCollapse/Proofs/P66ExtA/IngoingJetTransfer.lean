module

public import CriticalCollapse.Proofs.P66ExtA.MatchedCorner
public import CriticalCollapse.Proofs.P66ExtA.DevelopmentIdentification
public import CriticalCollapse.Proofs.ExtOwnerD.DomainCoefficients

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set
set_option autoImplicit false

/-- Graph nodes P66-CORNER and
P:exterior-region-epsilon-proposition#generalized-aux-bootstrap
(P66-CLOSE §4.2; P66-BOOTSTRAP §§1.2–1.3): boundary jets of an arbitrary
relatively open exterior development agree with those of a fixed closed
strip attaining the same characteristic datum across zero. A positive
bottom strip is obtained internally; full-width existence and maximality
are unnecessary. All derivatives retain their actual closed domains.
This is an analytic registration lemma, not a STRIP2-G contract. -/
theorem ingoingJets_of_closedStrip
    {k : ℕ} (hk : k ≤ 3) {a b lo W Λ : ℝ}
    (hab : a < b) (hlo : lo < 0) (hW : 0 < W)
    {D : Set (ℝ × ℝ)} {Ωs rs φs Ωe re φe : ℝ × ℝ → ℝ}
    {dφ dω dr : ℝ → ℝ}
    (hStrip : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc lo 0) Ωs rs φs)
    (hExterior : IsDoubleNullSolution k Λ D Ωe re φe)
    (hrel : ∃ O, IsOpen O ∧ D = O ∩ (Icc a b ×ˢ Icc 0 W))
    (hbottom : ∀ u ∈ Icc a b, (u,0) ∈ D)
    (hleft : ∀ w ∈ Icc 0 W, (b,w) ∈ D)
    (hStripRadius : ∀ p ∈ Icc a b ×ˢ Icc lo 0, 0 < rs p)
    (hExteriorRadius : ∀ p ∈ D, 0 < re p)
    (hTrace : ∀ u ∈ Icc a b,
      Ωs (u,0) = Ωe (u,0) ∧ rs (u,0) = re (u,0) ∧ φs (u,0) = φe (u,0))
    (hDatumφ : ContDiffOn ℝ 3 dφ (Icc lo W))
    (hDatumω : ContDiffOn ℝ 3 dω (Icc lo W))
    (hDatumr : ContDiffOn ℝ 4 dr (Icc lo W))
    (hStripData : ∀ w ∈ Icc lo 0,
      φs (b,w) = dφ w ∧ Real.log (Ωs (b,w)) = dω w ∧ rs (b,w) = dr w)
    (hExteriorData : ∀ w ∈ Icc 0 W,
      φe (b,w) = dφ w ∧ Real.log (Ωe (b,w)) = dω w ∧ re (b,w) = dr w) :
    let S := Icc a b ×ˢ Icc lo 0
    (∀ u ∈ Icc a b,
      (∀ j ≤ k, ((partialV D)^[j] φe) (u,0) = ((partialV S)^[j] φs) (u,0)) ∧
      (∀ j ≤ k, ((partialV D)^[j] (fun p => Real.log (Ωe p))) (u,0) =
        ((partialV S)^[j] (fun p => Real.log (Ωs p))) (u,0)) ∧
      (∀ j ≤ k+1, ((partialV D)^[j] re) (u,0) = ((partialV S)^[j] rs) (u,0))) ∧
    (∀ u ∈ Icc a b,
      partialU D φe (u,0) = partialU S φs (u,0) ∧
      partialU D re (u,0) = partialU S rs (u,0)) := by
  let S := Icc a b ×ˢ Icc lo 0
  obtain ⟨t,ht,htW,hQD⟩ := Ren227.exists_bottomStrip hW hrel hbottom
  let Q := Icc a b ×ˢ Icc 0 t
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc ht)
  have hsQ : IsDoubleNullSolution k Λ Q Ωe re φe :=
    Model2.isDoubleNullSolution_mono hExterior hQD hQ
  have h0s : (0 : ℝ) ∈ Icc lo 0 := ⟨hlo.le,le_rfl⟩
  have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl,ht.le⟩
  have h0W : (0 : ℝ) ∈ Icc 0 W := ⟨le_rfl,hW.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have hφ := corner_traceJets hab hlo hW hStrip.2.2.2.2.1 hDatumφ
    (fun w hw => (hStripData w hw).1)
  have hωs : ContDiffOn ℝ 3 (fun p => Real.log (Ωs p)) S :=
    hStrip.2.2.1.log (fun p hp => (hStrip.2.2.2.2.2.1 p hp).ne')
  have hω := corner_traceJets hab hlo hW hωs hDatumω
    (fun w hw => (hStripData w hw).2.1)
  have hr := corner_traceJets hab hlo hW hStrip.2.2.2.1 hDatumr
    (fun w hw => (hStripData w hw).2.2)
  have hωe : ContDiffOn ℝ k (fun p => Real.log (Ωe p)) D :=
    hExterior.2.2.1.log (fun p hp => (hExterior.2.2.2.2.2.1 p hp).ne')
  have jet {m j : ℕ} {F : ℝ × ℝ → ℝ} {datum : ℝ → ℝ}
      (hF : ContDiffOn ℝ m F D) (hd : EqOn (fun w => F (b,w)) datum (Icc 0 W))
      (hj : j ≤ m) : ((partialV Q)^[j] F) (b,0) =
        iteratedDerivWithin j datum (Icc 0 W) 0 := by
    rw [Ren227.iterate_partialV_subset hQD hQ hExterior.2.1 hF hj ⟨hb,h0t⟩,
      Bt233.iterate_partialV_trace (uniqueDiffOn_Icc hW) hExterior.2.1 hleft j
        (hF.of_le (by exact_mod_cast hj)) 0 h0W,
      iteratedDerivWithin_congr hd h0W]
  have hsK : IsDoubleNullSolution k Λ S Ωs rs φs :=
    ⟨hExterior.1,hStrip.2.1,
      hStrip.2.2.1.of_le (by exact_mod_cast hk),
      hStrip.2.2.2.1.of_le (by exact_mod_cast (show k+1 ≤ 4 by omega)),
      hStrip.2.2.2.2.1.of_le (by exact_mod_cast hk),
      hStrip.2.2.2.2.2.1,hStrip.2.2.2.2.2.2⟩
  let N : Bnc04b.AuxiliaryJetInterface k Λ := {
    a := a, b := b, x0 := 0, J := Icc lo 0, K := Icc 0 t,
    ab := hab, ordJ := ordConnected_Icc, ordK := ordConnected_Icc,
    nontrivJ := ⟨lo,⟨le_rfl,hlo.le⟩,0,h0s,hlo.ne⟩,
    nontrivK := ⟨0,h0t,t,⟨ht.le,le_rfl⟩,ht.ne⟩,
    memJ := h0s, memK := h0t,
    left := ⟨Ωs,rs,φs,hsK,hStripRadius⟩,
    right := ⟨Ωe,re,φe,hsQ,fun p hp => hExteriorRadius p (hQD hp)⟩,
    lapse := fun u hu => (hTrace u hu).1,
    radius := fun u hu => (hTrace u hu).2.1,
    scalar := fun u hu => (hTrace u hu).2.2 }
  have hT := corner_transportJets N
    (fun j hj => (hφ j (hj.trans hk)).trans
      (jet hExterior.2.2.2.2.1 (fun w hw => (hExteriorData w hw).1) hj).symm)
    (fun j hj => (hω j (hj.trans hk)).trans
      (jet hωe (fun w hw => (hExteriorData w hw).2.1) hj).symm)
    (by
      have he := (hr 1 (by omega)).trans
        (jet hExterior.2.2.2.1 (fun w hw => (hExteriorData w hw).2.2)
          (by omega : 1 ≤ k+1)).symm
      simpa only [Function.iterate_one] using he)
  have tangent {F G : ℝ × ℝ → ℝ}
      (hF : ContDiffOn ℝ 1 F D) (hG : ContDiffOn ℝ 1 G S)
      (he : EqOn (fun u => F (u,0)) (fun u => G (u,0)) (Icc a b))
      (u : ℝ) (hu : u ∈ Icc a b) : partialU D F (u,0) = partialU S G (u,0) := by
    have hp : (u,0) ∈ Q := ⟨hu,h0t⟩
    have hf := Calc.hasDerivWithinAt_slice_partialU h0t
      ((hF.mono hQD).differentiableOn one_ne_zero (u,0) hp)
    have hg := Calc.hasDerivWithinAt_slice_partialU h0s
      (hG.differentiableOn one_ne_zero (u,0) ⟨hu,h0s⟩)
    calc
      partialU D F (u,0) = partialU Q F (u,0) :=
        (Model2.partialU_subset hQD hQ hp (hF.differentiableOn one_ne_zero _ (hQD hp))).symm
      _ = derivWithin (fun u => F (u,0)) (Icc a b) u :=
        (hf.derivWithin ((uniqueDiffOn_Icc hab) u hu)).symm
      _ = derivWithin (fun u => G (u,0)) (Icc a b) u := derivWithin_congr he (he hu)
      _ = partialU S G (u,0) := hg.derivWithin ((uniqueDiffOn_Icc hab) u hu)
  constructor
  · intro u hu
    have hp : (u,0) ∈ Q := ⟨hu,h0t⟩
    obtain ⟨hrT,hωT,hφT⟩ := hT u hu
    exact ⟨fun j hj => (Ren227.iterate_partialV_subset hQD hQ hExterior.2.1
        hExterior.2.2.2.2.1 hj hp).symm.trans (hφT j hj).symm,
      fun j hj => (Ren227.iterate_partialV_subset hQD hQ hExterior.2.1 hωe hj hp).symm.trans
        (hωT j hj).symm,
      fun j hj => (Ren227.iterate_partialV_subset hQD hQ hExterior.2.1
        hExterior.2.2.2.1 hj hp).symm.trans (hrT j hj).symm⟩
  · intro u hu
    exact ⟨tangent
      (hExterior.2.2.2.2.1.of_le (by norm_cast; have := hExterior.1; omega))
      (hStrip.2.2.2.2.1.of_le (by norm_num))
      (fun u hu => (hTrace u hu).2.2.symm) u hu,
      tangent (hExterior.2.2.2.1.of_le (by norm_cast; have := hExterior.1; omega))
      (hStrip.2.2.2.1.of_le (by norm_num))
      (fun u hu => (hTrace u hu).2.1.symm) u hu⟩

end CriticalCollapse.P66ExtA
