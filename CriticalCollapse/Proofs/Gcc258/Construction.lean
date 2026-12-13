module

public import CriticalCollapse.Proofs.Gcc258.Assembly

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set LocRi191 Loc4 GtCt14 SmallSet2.Unique CentreExt

/--: the radius of the WHOLE centre datum, used on
every subinterval without any monotonicity assumption on delta14. -/
noncomputable def mixedCentreRadius (Λ u₁ uS : ℝ) (a : ℝ → ℝ) : ℝ :=
  4*(1+|Λ|+(max 1 (fC2Norm u₁ (uS-u₁) a))^2)

/--: the order-two threshold delta^(2) at the
whole centre radius. Higher datum norms do not enter this threshold. -/
noncomputable def mixedCentreCutoff (Λ u₁ uS : ℝ) (a : ℝ → ℝ) : ℝ :=
  min 1 (min (delta14 (mixedCentreRadius Λ u₁ uS a))
    ((2*mixedCentreRadius Λ u₁ uS a)^(-(1/2 : ℝ))))

/--: the centre width selected before constructing
any solution pieces. This is the GG-SMR route, with no delta14' restriction. -/
noncomputable def mixedCentreWidth (Λ u₁ uS η : ℝ) (a : ℝ → ℝ) : ℝ :=
  min (mixedCentreCutoff Λ u₁ uS a / 2) (η/2)

/-- Graph node GT-CONT-C, constants: the
centre width is positive, bounded by eta/2, and twice it fits the fixed
order-two threshold of the whole datum. -/
theorem gtContC_centreWidth {Λ u₁ uS η : ℝ} {a : ℝ → ℝ} (hη : 0 < η) :
    0 < mixedCentreWidth Λ u₁ uS η a ∧
      2*mixedCentreWidth Λ u₁ uS η a ≤ η ∧
      2*mixedCentreWidth Λ u₁ uS η a ≤ mixedCentreCutoff Λ u₁ uS a := by
  have hM : 4 ≤ mixedCentreRadius Λ u₁ uS a := by
    unfold mixedCentreRadius
    nlinarith [abs_nonneg Λ,sq_nonneg (max 1 (fC2Norm u₁ (uS-u₁) a))]
  have hd := (delta14_properties hM (le_refl (delta14 (mixedCentreRadius Λ u₁ uS a)))).1
  have hcut : 0 < mixedCentreCutoff Λ u₁ uS a := by
    unfold mixedCentreCutoff
    exact lt_min zero_lt_one (lt_min hd (Real.rpow_pos_of_pos (by linarith) _))
  refine ⟨lt_min (by positivity) (by positivity),?_,?_⟩
  · have := min_le_right (mixedCentreCutoff Λ u₁ uS a / 2) (η/2)
    change 2 * min _ _ ≤ η
    linarith
  · have := min_le_left (mixedCentreCutoff Λ u₁ uS a / 2) (η/2)
    change 2 * min _ _ ≤ _
    linarith

/-- Graph node GT-CONT-C, collar construction:
bare mixed data produce a backward development whose domain is exactly the
collar with the fixed whole-datum centre width and some positive cone width
at most eta/2. No nonemptiness, overlap or strip premise is assumed. -/
theorem gtContC_construct {k : ℕ} {Λ u₁ uS X₂ η : ℝ} {a : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : MixedData k Λ u₁ uS X₂ η a XL Ω r φ) :
    ∃ aN > 0, aN ≤ η/2 ∧
      ∃ d : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂)
        centerLine a (fun p => Real.exp (mixedDatum uS a XL p).2.1)
        (fun p => (mixedDatum uS a XL p).1) (fun p => (mixedDatum uS a XL p).2.2),
        d.domain = mixedCollar u₁ uS X₂ (mixedCentreWidth Λ u₁ uS η a) aN := by
  classical
  let δ := mixedCentreWidth Λ u₁ uS η a
  obtain ⟨hδ,hδη,hcut⟩ := gtContC_centreWidth (a := a) (Λ := Λ) (u₁ := u₁) (uS := uS) h.eta_pos
  have H : ∀ I : CentreInterval u₁ uS δ,
      ∃ X : Triple, X ∈ classUJ Λ a I.left (I.right-I.left) ∧
        IsDoubleNullSolution k Λ (centreTriangle I.left I.right)
          (fun p => Real.exp (toNullField X.2.1 p)) (toNullField X.1) (toNullField X.2.2) := by
    intro I
    obtain ⟨X,hX,_,hsol,_⟩ := gtContC_centreTriangle h.order hΛ h.u_lt h.centre_regular
      (sub_pos.mpr I.nondegenerate) I.lower (by simpa using I.upper)
      (I.width.trans hcut)
    exact ⟨X,hX,by simpa only [add_sub_cancel] using hsol⟩
  choose Sg hSg hsSg using H
  obtain ⟨uA,huA,hu,r₀,Y,hr₀,hY,hp,hL,hB⟩ := gtContC_coneStrip h
  obtain ⟨d,hd⟩ := gtContC_assemble hΛ h hδ hδη huA hu Sg hSg hsSg hr₀ hY hp hL hB
  exact ⟨uS-uA,sub_pos.mpr hu,by linarith [huA.1],d,hd⟩

end CriticalCollapse.Gcc258
