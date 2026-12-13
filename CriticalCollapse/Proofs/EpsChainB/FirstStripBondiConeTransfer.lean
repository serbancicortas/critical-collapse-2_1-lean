module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripBondiFibreJets
public import CriticalCollapse.Proofs.EpsChainB.FirstStripBondiSideBounds

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set BdBondi

/-- RIIE1-E (E4). The scalar jet bounds on the two corrected strip sides
transfer to the canonical physical radius datum, including the seam.
The closed interval used for differentiating along a chart side
stays entirely on that side. -/
theorem firstStrip_bondiConeTransfer {D : Set (ℝ × ℝ)}
    {u a s b B : ℝ} {r φ : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    {w : ℝ × ℝ → ℝ × ℝ}
    (has : a < s) (hsb : s < b)
    (hMap : MapsTo (fun v => ((u,v) : ℝ × ℝ)) (Icc a b) D)
    (hg : StrictMonoOn g (Icc a b)) (hgC : ContinuousOn g (Icc a b))
    (hr : ContDiffOn ℝ 3 (fun v => r (u,v)) (Icc a b))
    (hφ : ContDiffOn ℝ 3 (fun v => φ (u,v)) (Icc a b))
    (hrV : ∀ v ∈ Icc a b, 0 < derivWithin (fun v => r (u,v)) (Icc a b) v)
    (hInv : ∀ p ∈ D, w (p.1,g p.2) = p)
    (hValue : ∀ v ∈ Icc a b, |φ (u,v)| ≤ B) :
    let Z := fun p : ℝ × ℝ => (p.1,g p.2)
    let rhat := r ∘ w
    let φhat := φ ∘ w
    (∀ v ∈ Icc a b, v ≠ s →
      let T := Z '' (D ∩ Prod.snd ⁻¹' (if v < s then Iio s else Ioi s))
      UniqueDiffOn ℝ T ∧ ContDiffOn ℝ 4 rhat T ∧ ContDiffOn ℝ 3 φhat T ∧
      (∀ p ∈ T, partialV T rhat p ≠ 0) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((radial T rhat)^[j] φhat) (u,g v)| ≤ B) →
    let J := Icc (r (u,a)) (r (u,b))
    let f := (fun v => φ (u,v)) ∘ Function.invFunOn (fun v => r (u,v)) (Icc a b)
    ContDiffOn ℝ 3 f J ∧
      ∀ j : ℕ, j ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin j f J ρ| ≤ B := by
  intro Z rhat φhat hSide J f
  let R := fun v => r (u,v)
  let P := fun v => φ (u,v)
  let I := Icc a b
  have hab := has.trans hsb
  obtain ⟨hrab,hRange,_,hf,hPull⟩ := RiiEps.radial_compact_chart hab hr hφ hrV
  change MapsTo R I J at hRange
  change ContDiffOn ℝ 3 f J at hf
  change EqOn (f ∘ R) P I at hPull
  have localInterval (v : ℝ) (hv : v ∈ I) (hvs : v ≠ s) :
      ∃ l k, l < k ∧ v ∈ Icc l k ∧ Icc l k ⊆ I ∧
        Icc l k ⊆ (if v < s then Iio s else Ioi s) := by
    rcases hvs.lt_or_gt with h | h
    · refine ⟨a,(v+s)/2,by linarith only [hv.1,h],⟨hv.1,by linarith only [h]⟩,
        Icc_subset_Icc le_rfl (by linarith only [h,hsb]),?_⟩
      rw [ite_eq_left h]
      exact fun t ht => ht.2.trans_lt (by linarith only [h])
    · refine ⟨(s+v)/2,b,by linarith only [hv.2,h],⟨by linarith only [h],hv.2⟩,
        Icc_subset_Icc (by linarith only [has,h]) le_rfl,?_⟩
      rw [ite_eq_right (not_lt_of_ge h.le)]
      exact fun t ht => (by linarith only [h] : s < (s+v)/2).trans_le ht.1
  apply firstStrip_bondiScalarBoundsIncludeSeam hab hsb hr hφ hrV
  intro j hj v hv hvs
  change |iteratedDerivWithin j f J (R v)| ≤ B
  rcases eq_or_ne j 0 with rfl | hj₀
  · rw [iteratedDerivWithin_zero]
    exact (congrArg abs (hPull hv)).le.trans (hValue v hv)
  obtain ⟨l,k,hlk,hvJ,hSub,hOneSide⟩ := localInterval v hv hvs
  let T := Z '' (D ∩ Prod.snd ⁻¹' (if v < s then Iio s else Ioi s))
  obtain ⟨hT,hrhat,hφhat,hSlope,hBound⟩ := hSide v hv hvs
  let Ic := Icc (g l) (g k)
  have hGl : l ∈ Icc l k := ⟨le_rfl,hlk.le⟩
  have hGk : k ∈ Icc l k := ⟨hlk.le,le_rfl⟩
  have hEnds : g l < g k := hg (hSub hGl) (hSub hGk) hlk
  have hCover : g '' Icc l k = Ic :=
    (hgC.mono hSub).image_Icc_of_monotoneOn hlk.le (hg.mono hSub).monotoneOn
  have hAt (x : ℝ) (hx : x ∈ Ic) :
      (u,x) ∈ T ∧ rhat (u,x) ∈ J ∧ f (rhat (u,x)) = φhat (u,x) := by
    obtain ⟨y,hy,rfl⟩ := hCover.symm ▸ hx
    have hm := hMap (hSub hy)
    have hZ : (u,g y) ∈ T := ⟨(u,y),⟨hm,hOneSide hy⟩,rfl⟩
    have hw := hInv (u,y) hm
    have hRI : rhat (u,g y) = R y := congrArg r hw
    have hPI : φhat (u,g y) = P y := congrArg φ hw
    exact ⟨hZ,hRI.symm ▸ hRange (hSub hy),by rw [hRI,hPI]; exact hPull (hSub hy)⟩
  have hGV : g v ∈ Ic := hCover ▸ mem_image_of_mem g hvJ
  have hJets := firstStrip_bondiFibreJets hEnds hT (uniqueDiffOn_Icc hrab) hrhat hφhat hf hSlope
    (fun x hx => (hAt x hx).1) (fun x hx => (hAt x hx).2.1) (fun x hx => (hAt x hx).2.2) j hj (g v) hGV
  have hp : rhat (u,g v) = R v := congrArg r (hInv (u,v) (hMap hv))
  rw [hp] at hJets
  rw [hJets]
  exact hBound j (by omega) hj

end CriticalCollapse.EpsChainB
