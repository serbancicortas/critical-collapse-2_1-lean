module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.AttainedBondi
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.ComparisonCone

@[expose] public section

namespace CriticalCollapse.Cond

open Set C3xCont212 DoubleNull Geom LocRi191

/-- Bondi rows on later incoming cones can be read using the derivatives
of the same fields on the full frozen carrier. Uniform estimates for
these rows then extend to the original incoming cone. -/
theorem exteriorComparison_bondiRows_to_incoming
    {a b W : ℝ} {D : Set (ℝ × ℝ)} {r f reference bound : ℝ × ℝ → ℝ}
    {j : ℕ} (hab : a < b) (hW : 0 < W)
    (hD : kR a b 0 W ⊆ D) (hr : DifferentiableOn ℝ r D)
    (hReg : ∀ i < j, DifferentiableOn ℝ ((BdBondi.radial D r)^[i] f) D)
    (hf : ContinuousOn ((BdBondi.radial D r)^[j] f) (kR a b 0 W))
    (hRef : ContinuousOn reference (kR a b 0 W))
    (hBound : ContinuousOn bound (kR a b 0 W))
    (hLater : ∀ a' ∈ Ioo a b, ∀ p ∈ kR a' b 0 W,
      |((BdBondi.radial (kR a' b 0 W) r)^[j] f) p - reference p| ≤ bound p) :
    ∀ p ∈ kR a b 0 W,
      |((BdBondi.radial D r)^[j] f) p - reference p| ≤ bound p := by
  apply exteriorComparison_extend_to_incoming hab (hf.sub hRef).abs hBound
  intro a' ha' p hp
  have hSub : kR a' b 0 W ⊆ D :=
    fun _ hz => hD ⟨⟨ha'.1.le.trans hz.1.1,hz.1.2⟩,hz.2⟩
  have hUD : UniqueDiffOn ℝ (kR a' b 0 W) :=
    (uniqueDiffOn_Icc ha'.2).prod (uniqueDiffOn_Icc hW)
  have he := exteriorBondi_radialRestrict hSub hUD hr
    (fun _ _ => rfl) (fun _ _ => rfl) hReg j le_rfl hp
  change |((BdBondi.radial D r)^[j] f) p - reference p| ≤ bound p
  rw [← he]
  exact hLater a' ha' p hp

/-- The analogous extension for double-null first derivatives in a
constant coordinate direction. The derivative and its reference keep
their original coordinate meanings at the incoming boundary. -/
theorem exteriorComparison_firstRow_to_incoming
    {a b W : ℝ} {D : Set (ℝ × ℝ)} {f reference bound : ℝ × ℝ → ℝ}
    {e : ℝ × ℝ}
    (hab : a < b) (hW : 0 < W)
    (hD : kR a b 0 W ⊆ D) (hf : DifferentiableOn ℝ f D)
    (hDf : ContinuousOn (fun p => fderivWithin ℝ f D p e) (kR a b 0 W))
    (hRef : ContinuousOn reference (kR a b 0 W))
    (hBound : ContinuousOn bound (kR a b 0 W))
    (hLater : ∀ a' ∈ Ioo a b, ∀ p ∈ kR a' b 0 W,
      |fderivWithin ℝ f (kR a' b 0 W) p e - reference p| ≤ bound p) :
    ∀ p ∈ kR a b 0 W, |fderivWithin ℝ f D p e - reference p| ≤ bound p := by
  apply exteriorComparison_extend_to_incoming hab (hDf.sub hRef).abs hBound
  intro a' ha' p hp
  have hSub : kR a' b 0 W ⊆ D :=
    fun _ hz => hD ⟨⟨ha'.1.le.trans hz.1.1,hz.1.2⟩,hz.2⟩
  have hUD : UniqueDiffOn ℝ (kR a' b 0 W) :=
    (uniqueDiffOn_Icc ha'.2).prod (uniqueDiffOn_Icc hW)
  have he := fderivWithin_subset hSub (hUD p hp) (hf p (hSub hp))
  change |fderivWithin ℝ f D p e - reference p| ≤ bound p
  rw [← he]
  exact hLater a' ha' p hp

/-- Convert the frozen terminal lapse product to the exponential of
the logarithmic terminal datum used by the rectangle interfaces. -/
theorem exteriorComparison_terminalData {b W ε q : ℝ} {I : Set ℝ}
    {Ω r φ ΩT rT φT : ℝ × ℝ → ℝ} {T V : ℝ → ℝ}
    (hb : b < 0) (hV : MapsTo V (Icc 0 W) I)
    (hInv : RightInvOn V T (Icc 0 W))
    (hΩ : ∀ v ∈ I, 0 < Ω (b,v))
    (hTrace : ∀ v ∈ I, rT (b,T v) = r (b,v) ∧
      φT (b,T v) = (1-ε) * φ (b,v) ∧
      ΩT (b,T v) = |b|^(-(ε*q*(2-ε))) * Ω (b,v)) :
    let XL := fun w => (r (b,V w),-ε*q*(2-ε)*Real.log |b|+Real.log (Ω (b,V w)),
      (1-ε)*φ (b,V w))
    ∀ w ∈ Icc 0 W,
      ΩT (b,w) = Real.exp (XL w).2.1 ∧ rT (b,w) = (XL w).1 ∧ φT (b,w) = (XL w).2.2 := by
  intro XL w hw
  obtain ⟨hr,hφ,hL⟩ := hTrace (V w) (hV hw)
  rw [hInv hw] at hr hφ hL
  refine ⟨?_,hr,hφ⟩
  dsimp only [XL]
  rw [hL,Real.exp_add,Real.exp_log (hΩ (V w) (hV hw)),
    Real.rpow_def_of_pos (abs_pos.mpr hb.ne)]
  congr 2
  ring

/-- The positive-label restriction of the frozen solution is a full
backward rectangle development with its actual zero-label trace and
the prescribed terminal data. This construction applies to every
later incoming cone without changing any of its fields. -/
theorem exteriorComparison_development_from_traces
    {a b W Λ : ℝ} {PT : Set (ℝ × ℝ)} {ΩT rT φT : ℝ × ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} (hW : 0 < W)
    (hPT : kR a b 0 W ⊆ PT)
    (hSol : IsDoubleNullSolution 3 Λ PT ΩT rT φT)
    (hPos : ∀ p ∈ PT, 0 < rT p)
    (hTerm : ∀ w ∈ Icc 0 W, ΩT (b,w) = Real.exp (XL w).2.1 ∧
      rT (b,w) = (XL w).1 ∧ φT (b,w) = (XL w).2.2) :
    let XB := fun u => (rT (u,0),Real.log (ΩT (u,0)),φT (u,0))
    let data := rectangleDatum b XB XL
    ∀ a' ∈ Ico a b,
      let K := kR a' b 0 W
      ∃ d : BackwardDevelopment 2 Λ K (dataR a' b 0 W) ∅ (fun _ => 0)
        (fun p => Real.exp (data p).2.1) (fun p => (data p).1) (fun p => (data p).2.2),
      IsMaximalBackwardDevelopment d ∧ d.domain = K ∧
      IsDoubleNullSolution 3 Λ K d.lapse d.radius d.scalar ∧
      d.lapse = ΩT ∧ d.radius = rT ∧ d.scalar = φT := by
  intro XB data a' ha' K
  have hSub : K ⊆ PT := fun _ hp => hPT ⟨⟨ha'.1.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have hUD : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc ha'.2).prod (uniqueDiffOn_Icc hW)
  have hSolK := Model2.isDoubleNullSolution_mono hSol hSub hUD
  have hLower : IsDoubleNullSolution 2 Λ K ΩT rT φT :=
    ⟨by norm_num,hSolK.2.1,hSolK.2.2.1.of_le (by norm_num),
      hSolK.2.2.2.1.of_le (by norm_num),hSolK.2.2.2.2.1.of_le (by norm_num),
      hSolK.2.2.2.2.2⟩
  have hContain : dataR a' b 0 W ⊆ K := by
    rintro ⟨u,w⟩ (h | h)
    · obtain ⟨rfl,hw⟩ := h
      exact ⟨⟨ha'.2.le,le_rfl⟩,hw⟩
    · obtain ⟨hu,rfl⟩ := h
      exact ⟨hu,⟨le_rfl,hW.le⟩⟩
  have hData (p : ℝ × ℝ) (hp : p ∈ dataR a' b 0 W) :
      ΩT p = Real.exp (data p).2.1 ∧ rT p = (data p).1 ∧ φT p = (data p).2.2 := by
    obtain ⟨u,w⟩ := p
    by_cases hu : u = b
    · subst u
      simpa [data,rectangleDatum] using hTerm w (hContain hp).2
    · have hw : w = 0 := by
        rcases hp with hl | hb
        · exact False.elim (hu hl.1)
        · exact hb.2
      subst w
      have hΩ : 0 < ΩT (u,0) := hSolK.2.2.2.2.2.1 _ (hContain hp)
      simp [data,rectangleDatum,XB,hu,Real.exp_log hΩ]
  let d : BackwardDevelopment 2 Λ K (dataR a' b 0 W) ∅ (fun _ => 0)
      (fun p => Real.exp (data p).2.1) (fun p => (data p).1) (fun p => (data p).2.2) :=
    { domain := K
      lapse := ΩT
      radius := rT
      scalar := φT
      sub := Subset.rfl
      relativeOpen := ⟨univ,isOpen_univ,(univ_inter K).symm⟩
      past := ⟨Subset.rfl,fun _ _ _ h _ => h⟩
      contains := hContain
      solution := hLower
      data := ⟨fun _ hp => (hData _ hp).1,fun _ hp => (hData _ hp).2.1,
        fun _ hp => (hData _ hp).2.2⟩
      positive := fun p hp _ => hPos p (hSub hp)
      centre := fun _ hp => False.elim hp.2 }
  exact ⟨d,fun e h _ _ _ => Subset.antisymm e.sub h,rfl,hSolK,rfl,rfl,rfl⟩

/-- Each strictly later incoming cone before the terminal cone satisfies
both the strict retained-radius condition and the epsilon cutoff of the
rectangle interfaces. The same epsilon works for the whole family. -/
theorem exteriorComparison_laterConeParameters
    {a ε VFlat : ℝ} {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (ha : -1 ≤ a) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hr : DifferentiableOn ℝ r D)
    (hSeg : MapsTo (fun u => (u,VFlat)) (Icc a (Elem.uEps ε)) D)
    (hU : ∀ u ∈ Icc a (Elem.uEps ε), partialU D r (u,VFlat) < 0)
    (hPos : ∀ u ∈ Icc a (Elem.uEps ε), 0 < r (u,VFlat)) :
    ∀ a' ∈ Ioo a (Elem.uEps ε),
      a' ∈ Ico a 0 ∧ r (a',VFlat) ∈ Ioo 0 (r (a,VFlat)) ∧
        ε ∈ Ioo 0 (min 1 (Elem.eps1 a')) := by
  intro a' ha'
  have ha0 := ha'.2.trans (Elem.uEps_neg hε.1)
  have hAbs : |a'| < 1 := by
    rw [abs_of_neg ha0]
    linarith [ha'.1]
  have hLog : 0 < Real.logb 2 (1 / |a'|) :=
    Real.logb_pos (by norm_num) ((lt_div_iff₀ (abs_pos.mpr ha0.ne)).mpr (by simpa using hAbs))
  have hE := (Elem.bn01_uIn_lt_uEps_iff ha0 hε.1).mp ha'.2
  have hCut : ε < Elem.eps1 a' := by
    simpa only [Elem.eps1,one_div_one_div] using one_div_lt_one_div_of_lt hLog hE
  refine ⟨⟨ha'.1.le,ha0⟩,?_,⟨hε.1,lt_min hε.2 hCut⟩⟩
  have hI : Icc a a' ⊆ Icc a (Elem.uEps ε) := Icc_subset_Icc_right ha'.2.le
  exact exteriorRetainedRadius_on_later_cone ha'.1 hr (fun _ hu => hSeg (hI hu))
    (fun u hu => hU u (hI hu)) (hPos a' ⟨ha'.1.le,ha'.2.le⟩)

end CriticalCollapse.Cond
