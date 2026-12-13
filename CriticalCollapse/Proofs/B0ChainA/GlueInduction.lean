module

public import CriticalCollapse.Proofs.B0x287.GlueJets
public import CriticalCollapse.Proofs.B0x287.GlueWord
public import CriticalCollapse.Proofs.B0ChainA.GlueWaveJets

@[expose] public section

namespace CriticalCollapse.B0ChainA

open Set B0 B0x287

/-- Graph node B0-SOL#glue-across-C, induction
intermediate: once the differentiated wave equations identify mixed jets from
lower jets, tangential differentiation on a noncharacteristic curve identifies
both pure jets. The jet families are source coordinate partials restricted to C;
the two derivative premises are their ordinary one-variable chain rules along C.
This theorem does not assert the analytic realization of those premises. -/
theorem glue_coupledJetInduction {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {slope : ℝ → ℝ} (hslope : ∀ u ∈ I, slope u ≠ 0)
    {J1 J2 : Fin 3 → ℕ → ℕ → ℝ → ℝ}
    (hder1 : ∀ i, ∀ a b : ℕ, ∀ u ∈ I,
      HasDerivWithinAt (J1 i a b) (J1 i (a + 1) b u + slope u * J1 i a (b + 1) u) I u)
    (hder2 : ∀ i, ∀ a b : ℕ, ∀ u ∈ I,
      HasDerivWithinAt (J2 i a b) (J2 i (a + 1) b u + slope u * J2 i a (b + 1) u) I u)
    (h00 : ∀ i, EqOn (J1 i 0 0) (J2 i 0 0) I)
    (h10 : ∀ i, EqOn (J1 i 1 0) (J2 i 1 0) I)
    (h01 : ∀ i, EqOn (J1 i 0 1) (J2 i 0 1) I)
    (hMixed : ∀ N : ℕ, 1 ≤ N →
      (∀ i, ∀ a b : ℕ, a + b ≤ N → EqOn (J1 i a b) (J2 i a b) I) →
      ∀ i, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b = N + 1 → EqOn (J1 i a b) (J2 i a b) I) :
    ∀ i, ∀ a b : ℕ, EqOn (J1 i a b) (J2 i a b) I := by
  have hfinite : ∀ N : ℕ, ∀ i, ∀ a b : ℕ, a + b ≤ N → EqOn (J1 i a b) (J2 i a b) I := by
    intro N
    induction N with
    | zero =>
      intro i a b hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a; subst b
      exact h00 i
    | succ N ih =>
      intro i a b hab
      by_cases hlow : a + b ≤ N
      · exact ih i a b hlow
      have hab' : a + b = N + 1 := by omega
      by_cases hN : N = 0
      · subst N
        have ha : a ≤ 1 := by omega
        have hb : b ≤ 1 := by omega
        interval_cases a <;> interval_cases b
        · exact h00 i
        · exact h01 i
        · exact h10 i
        · omega
      have hN1 : 1 ≤ N := by omega
      by_cases ha : a = 0
      · subst a
        have hb : b = N + 1 := by omega
        subst b
        intro u hu
        have he := derivWithin_congr (ih i 0 N (by omega)) (ih i 0 N (by omega) hu)
        rw [(hder1 i 0 N u hu).derivWithin (hI u hu),
          (hder2 i 0 N u hu).derivWithin (hI u hu)] at he
        have hm := hMixed N hN1 ih i 1 N (by omega) hN1 (by omega) hu
        apply mul_left_cancel₀ (hslope u hu)
        linarith
      by_cases hb : b = 0
      · subst b
        have ha' : a = N + 1 := by omega
        subst a
        intro u hu
        have he := derivWithin_congr (ih i N 0 (by omega)) (ih i N 0 (by omega) hu)
        rw [(hder1 i N 0 u hu).derivWithin (hI u hu),
          (hder2 i N 0 u hu).derivWithin (hI u hu)] at he
        have hm := hMixed N hN1 ih i N 1 hN1 (by omega) (by omega) hu
        simp only [zero_add] at he
        rw [hm] at he
        linarith
      exact hMixed N hN1 ih i a b (by omega) (by omega) hab'
  intro i a b
  exact hfinite (a + b) i a b le_rfl


/-- Graph node B0-SOL#glue-across-C:
the tangent derivative of every actual mixed jet is the required linear
combination of its next u and V jets, including at one-sided endpoints. -/
theorem glue_mixedCurveDerivative {I : Set ℝ} {D : Set (ℝ × ℝ)}
    (hd : Reg41LocalDomain D D) {f : ℝ × ℝ → ℝ} (hf : Reg41Smooth D f)
    {C : ℝ → ℝ} {u slope : ℝ} {a b : ℕ}
    (hC : HasDerivWithinAt C slope I u)
    (hmap : MapsTo (fun s => (s,C s)) I D) (hu : u ∈ I) :
    HasDerivWithinAt (fun s => mixedUV D a b f (s,C s))
      (mixedUV D (a+1) b f (u,C u) + slope * mixedUV D a (b+1) f (u,C u)) I u := by
  have hfs : Reg41LocalSmooth D D f := fun k p hp => hf k p hp
  have hvs := reg41LocalSmooth_along hd false b hfs
  have hms := reg41LocalSmooth_along hd true a hvs
  have hh := glue_curveDerivative (reg41LocalSmooth_diff hms (hmap hu)) hC hmap
  have hc := reg41Local_along_partial_comm hd true false a hvs (hmap hu)
  simp only [reg41Partial_false] at hc
  rw [← hc] at hh
  exact hh

/-- Graph node B0-SOL#glue-across-C:
the three physical wave sources are smooth wherever the source radius is nonzero.
This is the regularity used in the nonlinear jet induction. -/
theorem glue_waveSources_smooth {D : Set (ℝ × ℝ)}
    (hd : Reg41LocalDomain D D) {r l φ : ℝ × ℝ → ℝ} {Λ : ℝ}
    (hr : Reg41Smooth D r) (hl : Reg41Smooth D l) (hp : Reg41Smooth D φ)
    (hrn : ∀ x ∈ D, r x ≠ 0) :
    Reg41Smooth D (reg41G D r φ) ∧ Reg41Smooth D (reg41HL D Λ l φ) ∧
      Reg41Smooth D (reg41HR Λ l r) := by
  have hu : ∀ {f : ℝ × ℝ → ℝ}, Reg41Smooth D f → Reg41Smooth D (partialU D f) := by
    intro f hf k
    exact DoubleNull.contDiffOn_partialU (hf (k+1)) hd.unique
  have hv : ∀ {f : ℝ × ℝ → ℝ}, Reg41Smooth D f → Reg41Smooth D (partialV D f) := by
    intro f hf k
    exact DoubleNull.contDiffOn_partialV (hf (k+1)) hd.unique
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact (contDiffOn_const.mul ((((hu hr k).mul (hv hp k)).add
      ((hv hr k).mul (hu hp k))).mul ((hr k).inv hrn))).neg
  · intro k
    exact ((hu hp k).mul (hv hp k)).neg.add (contDiffOn_const.mul (hl k).exp)
  · intro k
    exact contDiffOn_const.mul ((hl k).exp.mul (hr k))


/-- Graph node B0-SOL#glue-across-C,
actual physical all-order jet step on the two smooth source domains. Index 0
is phi, index 1 log lapse, index 2 radius. Only C1 matching is assumed;
the coupled nonlinear wave equations supply every higher mixed jet. -/
theorem b0Sol_allJets_of_waveData {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {D1 D2 : Set (ℝ × ℝ)} {X1 X2 : Fin 3 → ℝ × ℝ → ℝ} {Λ : ℝ}
    {C slope : ℝ → ℝ}
    (hd1 : Reg41LocalDomain D1 D1) (hd2 : Reg41LocalDomain D2 D2)
    (hX1 : ∀ i, Reg41Smooth D1 (X1 i)) (hX2 : ∀ i, Reg41Smooth D2 (X2 i))
    (hr1 : ∀ x ∈ D1, X1 2 x ≠ 0) (hr2 : ∀ x ∈ D2, X2 2 x ≠ 0)
    (hmap1 : MapsTo (fun u => (u,C u)) I D1)
    (hmap2 : MapsTo (fun u => (u,C u)) I D2)
    (hC : ∀ u ∈ I, HasDerivWithinAt C (slope u) I u)
    (hslope : ∀ u ∈ I, slope u ≠ 0)
    (hmatch : ∀ i, EqOn (fun u => X1 i (u,C u)) (fun u => X2 i (u,C u)) I ∧
      EqOn (fun u => partialU D1 (X1 i) (u,C u))
        (fun u => partialU D2 (X2 i) (u,C u)) I ∧
      EqOn (fun u => partialV D1 (X1 i) (u,C u))
        (fun u => partialV D2 (X2 i) (u,C u)) I)
    (hwave1 : EqOn (partialU D1 (partialV D1 (X1 0))) (reg41G D1 (X1 2) (X1 0)) D1 ∧
      EqOn (partialU D1 (partialV D1 (X1 1))) (reg41HL D1 Λ (X1 1) (X1 0)) D1 ∧
      EqOn (partialU D1 (partialV D1 (X1 2))) (reg41HR Λ (X1 1) (X1 2)) D1)
    (hwave2 : EqOn (partialU D2 (partialV D2 (X2 0))) (reg41G D2 (X2 2) (X2 0)) D2 ∧
      EqOn (partialU D2 (partialV D2 (X2 1))) (reg41HL D2 Λ (X2 1) (X2 0)) D2 ∧
      EqOn (partialU D2 (partialV D2 (X2 2))) (reg41HR Λ (X2 1) (X2 2)) D2) :
    (∀ i, ∀ a b : ℕ,
      EqOn (fun u => mixedUV D1 a b (X1 i) (u,C u))
        (fun u => mixedUV D2 a b (X2 i) (u,C u)) I) ∧
    (∀ i, ∀ u ∈ I, ∀ j : ℕ,
      iteratedFDerivWithin ℝ j (X1 i) D1 (u,C u) =
        iteratedFDerivWithin ℝ j (X2 i) D2 (u,C u)) := by
  have hsrc1 := glue_waveSources_smooth hd1 (hX1 2) (hX1 1) (hX1 0) hr1 (Λ := Λ)
  have hsrc2 := glue_waveSources_smooth hd2 (hX2 2) (hX2 1) (hX2 0) hr2 (Λ := Λ)
  have hall : ∀ i, ∀ a b : ℕ,
      EqOn (fun u => mixedUV D1 a b (X1 i) (u,C u))
        (fun u => mixedUV D2 a b (X2 i) (u,C u)) I := by
    apply glue_coupledJetInduction hI hslope
      (fun i a b u hu => glue_mixedCurveDerivative hd1 (hX1 i) (hC u hu) hmap1 hu)
      (fun i a b u hu => glue_mixedCurveDerivative hd2 (hX2 i) (hC u hu) hmap2 hu)
      (fun i => (hmatch i).1) (fun i => (hmatch i).2.1) (fun i => (hmatch i).2.2)
    intro N hN ih i a b ha hb hab u hu
    have hjet : ∀ i, ∀ j ≤ (N-1)+1,
        iteratedFDerivWithin ℝ j (X1 i) D1 (u,C u) =
          iteratedFDerivWithin ℝ j (X2 i) D2 (u,C u) := by
      intro i j hj
      exact glue_frechetJets_of_mixedJets hd1 hd2 (hX1 i) (hX2 i) hmap1 hmap2
        (N := N) (fun a b hab => ih i a b hab) u hu j (by omega)
    obtain ⟨hG,hL,hR⟩ := glue_waveSourceFrechetJets hd1.unique hd2.unique
      (hmap1 hu) (hmap2 hu) (hX1 2 _) (hX2 2 _) (hX1 1 _) (hX2 1 _)
      (hX1 0 _) (hX2 0 _) (hr1 _ (hmap1 hu)) (hjet 2) (hjet 1) (hjet 0) (Λ := Λ)
    have order : a-1+(b-1) ≤ N-1 := by omega
    fin_cases i
    · exact (s1_mixedReduction hd1 (hX1 0 (a+b)) ha hb le_rfl hwave1.1 (hmap1 hu)).trans
        ((glue_mixedValue_of_frechet hd1 hd2 (hmap1 hu) (hmap2 hu)
          hsrc1.1 hsrc2.1 (fun j hj => hG j (hj.trans order))).trans
          (s1_mixedReduction hd2 (hX2 0 (a+b)) ha hb le_rfl hwave2.1 (hmap2 hu)).symm)
    · exact (s1_mixedReduction hd1 (hX1 1 (a+b)) ha hb le_rfl hwave1.2.1 (hmap1 hu)).trans
        ((glue_mixedValue_of_frechet hd1 hd2 (hmap1 hu) (hmap2 hu)
          hsrc1.2.1 hsrc2.2.1 (fun j hj => hL j (hj.trans order))).trans
          (s1_mixedReduction hd2 (hX2 1 (a+b)) ha hb le_rfl hwave2.2.1 (hmap2 hu)).symm)
    · exact (s1_mixedReduction hd1 (hX1 2 (a+b)) ha hb le_rfl hwave1.2.2 (hmap1 hu)).trans
        ((glue_mixedValue_of_frechet hd1 hd2 (hmap1 hu) (hmap2 hu)
          hsrc1.2.2 hsrc2.2.2 (fun j hj => hR j (hj.trans order))).trans
          (s1_mixedReduction hd2 (hX2 2 (a+b)) ha hb le_rfl hwave2.2.2 (hmap2 hu)).symm)
  refine ⟨hall, ?_⟩
  intro i u hu j
  exact glue_frechetJets_of_mixedJets hd1 hd2 (hX1 i) (hX2 i) hmap1 hmap2
    (N := j) (fun a b _ => hall i a b) u hu j le_rfl

end CriticalCollapse.B0ChainA
