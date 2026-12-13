module

public import CriticalCollapse.Proofs.CextO2.FarGeometry

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt CextO ZClass
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-closed, restriction step
: a Holder seminorm decreases upon restriction,
including when the restricted function is presented by an equal trace. -/
theorem holderSemi_mono_congr {Q D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hQD : Q ⊆ D) (he : EqOn f g Q) (β : ℝ) : holderSemi β Q f ≤ holderSemi β D g := by
  apply iSup₂_le
  intro x hx
  apply iSup₂_le
  intro y hy
  apply iSup_le
  intro hxy
  rw [he hx,he hy]
  exact le_iSup₂_of_le x (hQD hx) (le_iSup₂_of_le y (hQD hy) (le_iSup_of_le hxy le_rfl))

/-- Graph node GT-CT-PERS-L#J-closed, restriction step
: the source weighted seminorm decreases upon
restriction without changing the model rho weight or admissible pairs. -/
theorem weightedSemi_mono_congr {Q D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hQD : Q ⊆ D) (he : EqOn f g Q) (α : ℝ) : weightedSemi α Q f ≤ weightedSemi α D g := by
  apply iSup₂_le
  intro x hx
  apply iSup₂_le
  intro y hy
  apply iSup_le
  intro hxy
  rw [he hx,he hy]
  exact le_iSup₂_of_le x (hQD hx) (le_iSup₂_of_le y (hQD hy) (le_iSup_of_le hxy le_rfl))

/-- Graph node GT-CT-PERS-L#J-closed, restriction step
: the scalar Z seminorm decreases upon restriction. -/
theorem zSemi_mono_congr {Q D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hQD : Q ⊆ D) (he : EqOn f g Q) (α : ℝ) : zSemi α Q f ≤ zSemi α D g :=
  add_le_add (holderSemi_mono_congr hQD he _) (weightedSemi_mono_congr hQD he _)

/-- Graph node GT-CT-PERS-L#J-closed, restriction step
(776): equal partial families have equal pointwise maxima. -/
theorem maxAbsPartials_congr {n : ℕ} {Q : Set (ℝ × ℝ)}
    {v w : Fin (n+1) → (ℝ × ℝ → ℝ)}
    (he : ∀ i, EqOn (v i) (w i) Q) {p : ℝ × ℝ} (hp : p ∈ Q) :
    maxAbsPartials v p = maxAbsPartials w p := by
  unfold maxAbsPartials
  congr 1
  funext i
  rw [he i hp]

/-- Graph node GT-CT-PERS-L#J-closed, initial-segment step
: topTwo decreases on a smaller uniquely differentiable
closed carrier, with all derivatives restricted at their actual source order. -/
theorem topTwo_mono {Q D : Set (ℝ × ℝ)} {ω r φ : ℝ × ℝ → ℝ} {α : ℝ}
    (hQD : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D)
    (hω : ContDiffOn ℝ 2 ω D) (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 2 φ D) :
    topTwo α Q ω r φ ≤ topTwo α D ω r φ := by
  have eφ := secondPartials_subset hQD hQ hD hφ
  have eω := secondPartials_subset hQD hQ hD hω
  have er := thirdPartials_subset hQD hQ hD hr
  have hsup : supNorm Q (fun p => maxAbsPartials (secondPartials Q φ) p +
      maxAbsPartials (secondPartials Q ω) p+maxAbsPartials (thirdPartials Q r) p) ≤
      supNorm D (fun p => maxAbsPartials (secondPartials D φ) p +
        maxAbsPartials (secondPartials D ω) p+maxAbsPartials (thirdPartials D r) p) := by
    apply iSup₂_le
    intro p hp
    change ENNReal.ofReal |maxAbsPartials (secondPartials Q φ) p +
      maxAbsPartials (secondPartials Q ω) p+maxAbsPartials (thirdPartials Q r) p| ≤ _
    rw [maxAbsPartials_congr eφ hp,maxAbsPartials_congr eω hp,maxAbsPartials_congr er hp]
    exact le_iSup₂_of_le p (hQD hp) le_rfl
  have hφsemi : (⨆ i : Fin 3, zSemi α Q (secondPartials Q φ i)) ≤
      ⨆ i : Fin 3, zSemi α D (secondPartials D φ i) := by
    apply iSup_le
    intro i
    exact (zSemi_mono_congr hQD (eφ i) _).trans (le_iSup (fun i : Fin 3 => zSemi α D (secondPartials D φ i)) i)
  have hωsemi : (⨆ i : Fin 3, holderSemi (α-1/2) Q (secondPartials Q ω i)) ≤
      ⨆ i : Fin 3, holderSemi (α-1/2) D (secondPartials D ω i) := by
    apply iSup_le
    intro i
    exact (holderSemi_mono_congr hQD (eω i) _).trans (le_iSup (fun i : Fin 3 => holderSemi (α-1/2) D (secondPartials D ω i)) i)
  have hrsemi : (⨆ i : Fin 4, holderSemi (α-1/2) Q (thirdPartials Q r i)) ≤
      ⨆ i : Fin 4, holderSemi (α-1/2) D (thirdPartials D r i) := by
    apply iSup_le
    intro i
    exact (holderSemi_mono_congr hQD (er i) _).trans (le_iSup (fun i : Fin 4 => holderSemi (α-1/2) D (thirdPartials D r i)) i)
  exact add_le_add (add_le_add (add_le_add hsup hφsemi) hωsemi) hrsemi

/-- Graph node GT-CT-PERS-L#J-closed: the actual
truncated-triangle topTwo is monotone, so its finite-value set is an initial
segment. All closed-domain derivative equalities follow from the development. -/
theorem gtCtPersL_truncatedTopTwo_mono {Λ R a α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D) :
    MonotoneOn (fun τ => topTwo α (rhoTDomain (centreTriangle 0 τ))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ)) (Ioo 0 a) := by
  intro s hs t ht hst
  have hTD := truncatedTriangle_subset_lowerRegion hdev hfill ht.2
  have hsub : centreTriangle 0 t ⊆ D := fun p hp => (hTD hp).2.2.2
  have hsol := hdev.2.2.2.2.2.1
  apply topTwo_mono (Q := rhoTDomain (centreTriangle 0 s)) (D := rhoTDomain (centreTriangle 0 t))
    (fun q hq => ⟨hq.1,hq.2.1,hq.2.2.trans hst⟩)
    (uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hs.1))
    (uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle ht.1))
  · exact contDiffOn_pullbackRhoT ((hsol.2.2.1.log
      (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')).mono hsub)
  · exact contDiffOn_pullbackRhoT (hsol.2.2.2.1.mono hsub)
  · exact contDiffOn_pullbackRhoT (hsol.2.2.2.2.1.mono hsub)

end CriticalCollapse.CextO2
