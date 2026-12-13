module

public import CriticalCollapse.Proofs.Ext244.ResidualIdentity
public import CriticalCollapse.Proofs.Ext244.BackgroundLog

@[expose] public section
namespace CriticalCollapse.Ext244
open Set Cm232

/-- Graph node P:renormalized-phi-lemma#residual-bound (source L2014–2015,
L2033–2039), in the standing smallness setting: the actual residual
has exactly the three source terms. The normal and mixed log-radius
bounds are derived from the characteristic radius estimates. The positive
background collar, its jet locality, and every auxiliary-domain calculus
fact are discharged. Constants and the smallness threshold precede all
endpoints, fields and points; no auxiliary logarithmic bound is assumed. -/
theorem renormalizedPhiLemma_residualBound
    (n k : ℕ) (_hn : 4 ≤ n) (hk : 2 ≤ k) (C_H : ℝ) (hCH : 1 ≤ C_H) :
    let w := Elem.b0c n^2+1
    ∃ K U : ℝ, 0 < K ∧ 0 < U ∧ U ≤ 1/2 ∧
      ∀ {a b T S Λ : ℝ}, a < b → b < 0 → 0 < T → T ≤ 1 → 0 < S → |a| ≤ U →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let B := Icc a b ×ˢ Icc (-S) 0
      IsDoubleNullSolution k Λ B Ω r φ →
      (∀ u ∈ Icc a b, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV B)^[j] φ) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
      (∀ u ∈ Icc a b, ∀ j ≤ k,
        |mixedV (Icc a b) B j φ (u,0)| ≤ C_H*|u|^((j:ℝ)*w-1)) →
      (∀ u ∈ Icc a b, |r (u,0)+u/2| ≤ C_H*|u|^(w+1)) →
      (∀ u ∈ Icc a b, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV B)^[j] r) (u,0)| ≤ C_H*|u|^((j:ℝ)*w+1)) →
      (∀ u ∈ Icc a b, ∀ j ≤ k-1,
        |partialU B ((partialV B)^[j] r) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
      ∀ {D : Set (ℝ × ℝ)} (Ωa ra φa : ℝ × ℝ → ℝ),
      (∃ O, IsOpen O ∧ D = O ∩ (Icc a b ×ˢ Icc 0 T)) →
      IsDoubleNullSolution k Λ D Ωa ra φa →
      (∀ p ∈ D, 0 < ra p) →
      ∀ i : ℕ, i+1 ≤ k → ∀ p ∈ D,
      |renormalizedForcing {u | (u,p.2) ∈ D} D ra
        (Ren227.renormalizedScalarField k B φ φa) i p| ≤
      K*(p.2*|p.1|^(((i:ℝ)+2)*w-1) +
        (∑ l ∈ Finset.range (i+1), |p.1|^(((i-l:ℕ):ℝ)*w-1)*
          |((partialV B)^[l+1] (fun q => Real.log (r q))) (p.1,0)-
            ((partialV D)^[l+1] (fun q => Real.log (ra q))) p|) +
        ∑ l ∈ Finset.range (i+1), |p.1|^(((i+1-l:ℕ):ℝ)*w)*
          |partialU B ((partialV B)^[l] (fun q => Real.log (r q))) (p.1,0)-
            partialU D ((partialV D)^[l] (fun q => Real.log (ra q))) p|) := by
  dsimp only
  let w := Elem.b0c n^2+1
  have hw : 0 < w := by dsimp [w]; positivity
  obtain ⟨U,hU,hU1,hrange⟩ := Pa236.p52gPa_radius_range (C := C_H) hw
  obtain ⟨L,hL,hlog⟩ := renormalizedPhiLemma_backgroundLogBounds k C_H hCH
  let R := max C_H L
  have hR : 1 ≤ R := hCH.trans (le_max_left _ _)
  obtain ⟨K,hK,hbound⟩ := renormalizedPhiLemma_residualBound_of_characteristicLogBounds k hk R hR
  refine ⟨K,U,hK,hU,hU1,?_⟩
  intro a b T S Λ hab hb hT hT1 hS haU Ω r φ hbg hP hQ h5 h8 h9 D Ωa ra φa hrel ha hra i hi p hp
  let I := Icc a b
  let B := I ×ˢ Icc (-S) 0
  have hpoint : p ∈ Icc a b ×ˢ Icc 0 T := by
    obtain ⟨O,_,hDO⟩ := hrel
    rw [hDO] at hp
    exact hp.2
  have hu0 (u : ℝ) (hu : u ∈ Icc a b) : u < 0 := hu.2.trans_lt hb
  have huU (u : ℝ) (hu : u ∈ Icc a b) : |u| ≤ U := by
    have ha0 : a < 0 := hab.trans hb
    rw [abs_of_neg (hu0 u hu)]
    rw [abs_of_neg ha0] at haU
    linarith [hu.1]
  have hrange0 (u : ℝ) (hu : u ∈ Icc a b) : |u|/4 ≤ r (u,0) ∧ r (u,0) ≤ |u| :=
    hrange u (hu0 u hu) (huU u hu) _ (h5 u hu)
  have hr0 (u : ℝ) (hu : u ∈ Icc a b) : 0 < r (u,0) :=
    (by have hx : 0 < |u| := abs_pos.mpr (hu0 u hu).ne; positivity : 0 < |u|/4).trans_le (hrange0 u hu).1
  have hlogs := hlog hab hS r hbg.2.2.2.1 hr0 p.1 hpoint.1 w
    (abs_pos.mpr (hu0 p.1 hpoint.1).ne) (hrange0 p.1 hpoint.1).1 (hrange0 p.1 hpoint.1).2
    (h8 p.1 hpoint.1) (h9 p.1 hpoint.1)
  obtain ⟨s,hs,hsS,hrpos⟩ := Pa236.p52gPa_positive_background_strip hS
    hbg.2.2.2.1.continuousOn hr0
  let Bs := I ×ˢ Icc (-s) 0
  have hBs : Bs ⊆ B := prod_mono Subset.rfl (Icc_subset_Icc (by linarith) le_rfl)
  have hBsU : UniqueDiffOn ℝ Bs := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc (by linarith))
  have hsols := Model2.isDoubleNullSolution_mono hbg hBs hBsU
  have hj (f : ℝ × ℝ → ℝ) (u : ℝ) (j : ℕ) :
      ((partialV (Icc a b ×ˢ Icc (-s) 0))^[j] f) (u,0) = ((partialV B)^[j] f) (u,0) :=
    (p52gFb_normal_germ (p52gFb_strip_germ I hs hsS) j f).2
  have hm (f : ℝ × ℝ → ℝ) (u : ℝ) (j : ℕ) :
      partialU (Icc a b ×ˢ Icc (-s) 0) ((partialV (Icc a b ×ˢ Icc (-s) 0))^[j] f) (u,0) = partialU B ((partialV B)^[j] f) (u,0) :=
    p52gFb_mixed_germ (p52gFb_strip_germ I hs hsS) j f
  have hq (j : ℕ) : mixedV (Icc a b) (Icc a b ×ˢ Icc (-s) 0) j φ (p.1,0) = mixedV I B j φ (p.1,0) := by
    unfold mixedV
    apply derivWithin_congr
    · intro u _hu
      exact hj φ u j
    · exact hj φ p.1 j
  have hpsi : EqOn (Ren227.renormalizedScalarField k Bs φ φa)
      (Ren227.renormalizedScalarField k B φ φa) D := by
    intro q _hq
    unfold Ren227.renormalizedScalarField Ode.taylorPoly
    congr 1
    apply Finset.sum_congr rfl
    intro j _hj
    dsimp only
    rw [hj φ q.1 j]
  have hnum := hbound hab hT hs hsols.2.2.2.1 hsols.2.2.2.2.1
    (fun q hq => (hsols.2.2.2.2.2.2 q hq).1) hrpos hrel
    ha.2.2.2.1 ha.2.2.2.2.1 (fun q hq => (ha.2.2.2.2.2.2 q hq).1) hra hi hp
    w hw (abs_pos.mpr (hu0 p.1 hpoint.1).ne) ((huU p.1 hpoint.1).trans (hU1.trans (by norm_num)))
    (hpoint.2.2.trans hT1)
    (fun j hj0 hjk => by dsimp only; rw [hj φ p.1 j]; exact (hP p.1 hpoint.1 j hj0 hjk).trans (by dsimp [R]; gcongr; exact le_max_left _ _))
    (fun j hjk => by dsimp only; rw [hq j]; exact (hQ p.1 hpoint.1 j hjk).trans (by dsimp [R]; gcongr; exact le_max_left _ _))
    (fun j hjk => by dsimp only; rw [hm (fun q => Real.log (r q)) p.1 j]; exact (hlogs.2 j hjk).trans (by dsimp [R]; gcongr; exact le_max_right _ _))
    (fun j hj0 hjk => by dsimp only; rw [hj (fun q => Real.log (r q)) p.1 j]; exact (hlogs.1 j hj0 hjk).trans (by dsimp [R]; gcongr; exact le_max_right _ _))
  dsimp only at hnum
  rw [p52gFb_residual_congr hpsi i hp] at hnum
  simpa only [hj,hm] using hnum

end CriticalCollapse.Ext244
