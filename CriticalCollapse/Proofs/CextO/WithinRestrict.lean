module

public import CriticalCollapse.Proofs.CextO.TopTwo
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.CextO

open Set DoubleNull

/-- Graph node GT-CT-CEXT-O/route-pers-extension ( closure step): the
three second-partial components only depend on the field on their carrier. -/
theorem secondPartials_congr {Q : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (he : EqOn f g Q) (i : Fin 3) : EqOn (secondPartials Q f i) (secondPartials Q g i) Q := by
  intro p hp
  fin_cases i
  · exact partialU_congr (fun q hq => partialU_congr he hq) hp
  · exact partialU_congr (fun q hq => partialV_congr he hq) hp
  · exact partialV_congr (fun q hq => partialV_congr he hq) hp

/-- Graph node GT-CT-CEXT-O/route-pers-extension ( closure step): the
second partials on a closed smaller triangle agree with those within the development. -/
theorem secondPartials_subset {Q D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hQD : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 2 f D) (i : Fin 3) :
    EqOn (secondPartials Q f i) (secondPartials D f i) Q := by
  have hd : DifferentiableOn ℝ f D := hf.differentiableOn (by norm_num)
  have hU : EqOn (partialU Q f) (partialU D f) Q :=
    fun p hp => Model2.partialU_subset hQD hQ hp (hd p (hQD hp))
  have hV : EqOn (partialV Q f) (partialV D f) Q :=
    fun p hp => Model2.partialV_subset hQD hQ hp (hd p (hQD hp))
  have hdU := (contDiffOn_partialU (n := 1) hf hD).differentiableOn (by norm_num)
  have hdV := (contDiffOn_partialV (n := 1) hf hD).differentiableOn (by norm_num)
  intro p hp
  fin_cases i
  · exact (partialU_congr hU hp).trans (Model2.partialU_subset hQD hQ hp (hdU p (hQD hp)))
  · exact (partialU_congr hV hp).trans (Model2.partialU_subset hQD hQ hp (hdV p (hQD hp)))
  · exact (partialV_congr hV hp).trans (Model2.partialV_subset hQD hQ hp (hdV p (hQD hp)))

/-- Graph node GT-CT-CEXT-O/route-pers-extension ( closure step): the
third radius partials on smaller triangles agree with those within the development. -/
theorem thirdPartials_subset {Q D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hQD : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 3 f D) (i : Fin 4) :
    EqOn (thirdPartials Q f i) (thirdPartials D f i) Q := by
  have hd : DifferentiableOn ℝ f D := hf.differentiableOn (by norm_num)
  have hU : EqOn (partialU Q f) (partialU D f) Q :=
    fun p hp => Model2.partialU_subset hQD hQ hp (hd p (hQD hp))
  have hV : EqOn (partialV Q f) (partialV D f) Q :=
    fun p hp => Model2.partialV_subset hQD hQ hp (hd p (hQD hp))
  have hcfU := contDiffOn_partialU (n := 2) hf hD
  have hcfV := contDiffOn_partialV (n := 2) hf hD
  intro p hp
  fin_cases i
  · exact (secondPartials_congr hU 0 hp).trans (secondPartials_subset hQD hQ hD hcfU 0 hp)
  · exact (secondPartials_congr hV 0 hp).trans (secondPartials_subset hQD hQ hD hcfV 0 hp)
  · exact (secondPartials_congr hV 1 hp).trans (secondPartials_subset hQD hQ hD hcfV 1 hp)
  · exact (secondPartials_congr hV 2 hp).trans (secondPartials_subset hQD hQ hD hcfV 2 hp)

/-- Graph node GT-CT-CEXT-O/route-pers-extension (GT-CT-X L66,L675): each
unweighted top-partial Holder seminorm is bounded above by source topTwo. -/
theorem topTwo_holder_components_le {α : ℝ} {Q : Set (ℝ × ℝ)} {ω r φ : ℝ × ℝ → ℝ} :
    (∀ i : Fin 3, ZClass.holderSemi (α - 1 / 2) Q (secondPartials Q φ i) ≤ topTwo α Q ω r φ) ∧
    (∀ i : Fin 3, ZClass.holderSemi (α - 1 / 2) Q (secondPartials Q ω i) ≤ topTwo α Q ω r φ) ∧
    (∀ i : Fin 4, ZClass.holderSemi (α - 1 / 2) Q (thirdPartials Q r i) ≤ topTwo α Q ω r φ) := by
  let A := ZClass.supNorm Q (fun p => maxAbsPartials (secondPartials Q φ) p +
    maxAbsPartials (secondPartials Q ω) p + maxAbsPartials (thirdPartials Q r) p)
  let B := ⨆ i : Fin 3, ZClass.zSemi α Q (secondPartials Q φ i)
  let C := ⨆ i : Fin 3, ZClass.holderSemi (α - 1 / 2) Q (secondPartials Q ω i)
  let E := ⨆ i : Fin 4, ZClass.holderSemi (α - 1 / 2) Q (thirdPartials Q r i)
  have hB : B ≤ A + B + C + E := (le_add_left (le_refl B)).trans (le_self_add.trans le_self_add)
  have hC : C ≤ A + B + C + E := (le_add_left (le_refl C)).trans le_self_add
  have hE : E ≤ A + B + C + E := le_add_left (le_refl E)
  refine ⟨fun i => ?_, fun i => (le_iSup _ i).trans hC, fun i => (le_iSup _ i).trans hE⟩
  exact (le_self_add.trans (le_iSup (fun j : Fin 3 => ZClass.zSemi α Q (secondPartials Q φ j)) i)).trans hB

end CriticalCollapse.CextO
