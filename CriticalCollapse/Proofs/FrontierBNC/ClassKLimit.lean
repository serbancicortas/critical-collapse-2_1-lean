module

public import CriticalCollapse.Proofs.FrontierBNC.Compactness
public import CriticalCollapse.Proofs.FrontierBNC.LimitExtension
public import CriticalCollapse.Proofs.FrontierBNC.TopTrace

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.FrontierBNC

open Set Filter Topology Elem Bnc181 GtCt14 BnChainD BnChainE GGGou2

/-- BNC-05 in the common BNC-01 coordinate. The background cone fields are
the prescribed fields in this chart. The parameter continuity of the upper
edge is the BNC-02 chart property. Both traces and the field equations hold
on the closed limiting polygon. -/
theorem bnc05
    (n : ℕ) {a Λ εFam ε₀ B : ℝ} (hε₀ : ε₀ ∈ Ioo 0 εFam)
    {X : ℝ → ℝ} {P : Set (ℝ × ℝ)} {Ωb rb φb : ℝ × ℝ → ℝ}
    {f : ℝ → Fin 3 → ℝ × ℝ → ℝ} :
    let J₀ := Icc (ε₀/2) ((ε₀+εFam)/2)
    let u := uEps ε₀
    let D := fun ε => bnc04Domain a (uEps ε) (X ε)
    let K := D ε₀
    let S := bnc05OpenPolygon a u (X ε₀)
    let tdata := fun ε ξ =>
      let T := bndTopData P Ωb rb φb ε ξ
      (![Real.exp T.2.1,T.1,T.2.2] : Fin 3 → ℝ)
    IsDoubleNullSolution 3 Λ P Ωb rb φb →
    (∀ p ∈ P, 0 < partialV P rb p) →
    ContinuousOn X J₀ →
    (∀ ε ∈ J₀, a < uEps ε ∧ uEps ε < X ε ∧ D ε ⊆ P) →
    (∀ ε ∈ J₀, IsDoubleNullSolution 3 Λ (D ε) (f ε 0) (f ε 1) (f ε 2)) →
    0 < B →
    (∀ ε ∈ J₀, ∀ p ∈ D ε,
      (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
        (|((partialU (D ε))^[i] ((partialV (D ε))^[j] (f ε 0))) p| +
         |((partialU (D ε))^[i] ((partialV (D ε))^[j] (f ε 1))) p| +
         |((partialU (D ε))^[i] ((partialV (D ε))^[j] (f ε 2))) p|)) ≤ B ∧
      B⁻¹ ≤ f ε 0 p ∧ B⁻¹ ≤ partialV (D ε) (f ε 1) p) →
    (∀ ε ∈ J₀, ∀ t ∈ Icc a (uEps ε), f ε 1 (t,t) = 0 ∧
      partialV (D ε) (f ε 1) (t,t) = 1/2 ∧ f ε 0 (t,t) = 1 ∧
      f ε 2 (t,t) = (1-ε)*phiCenterLog (b0c n) t) →
    (∀ ε ∈ J₀, ∀ j, ∀ ξ ∈ Icc (uEps ε) (X ε), f ε j (uEps ε,ξ) = tdata ε ξ j) →
    ∀ εn : ℕ → ℝ, (∀ k, εn k ∈ J₀) → Tendsto εn atTop (𝓝 ε₀) →
    ∀ σ : ℕ → ℕ, StrictMono σ →
    ∃ (τ : ℕ → ℕ) (g : Fin 3 → ℝ × ℝ → ℝ), StrictMono τ ∧
      (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ S → ∀ j,
        TendstoUniformlyOn (fun k => bnc05Jet (D (εn (σ (τ k)))) (f (εn (σ (τ k))) j))
          (bnc05Jet K (g j)) atTop Q) ∧
      IsDoubleNullSolution 2 Λ K (g 0) (g 1) (g 2) ∧
      (∀ j, ContDiffOn ℝ 2 (g j) K ∧
        ∃ L : NNReal, LipschitzOnWith L (iteratedFDerivWithin ℝ 2 (g j) K) K) ∧
      (∀ j (w : List Bool), w.length = 2 →
        LipschitzOnWith B.toNNReal (wordPartial K w (g j)) K) ∧
      (∀ p ∈ K, B⁻¹ ≤ g 0 p ∧ B⁻¹ ≤ partialV K (g 1) p) ∧
      (∀ p ∈ K ∩ centerLine, g 1 p=0 ∧ partialV K (g 1) p=1/2 ∧
        g 0 p=1 ∧ g 2 p=(1-ε₀)*phiCenterLog (b0c n) p.1) ∧
      ∀ j, ∀ ξ ∈ Icc u (X ε₀), g j (u,ξ)=tdata ε₀ ξ j := by
  intro J₀ u D K S tdata hBg hBgPositive hXcont hGeom hSol hB hJets hCentre hTrace
    εn hmem hlim σ hσ
  let e := εn ∘ σ
  have hSeq (k : ℕ) : e k ∈ J₀ := hmem (σ k)
  have hLimit : Tendsto e atTop (𝓝 ε₀) := hlim.comp hσ.tendsto_atTop
  have hεJ : ε₀ ∈ J₀ := ⟨by linarith [hε₀.1],by linarith [hε₀.2]⟩
  have hLeft := (hGeom ε₀ hεJ).1
  have hWidth := (hGeom ε₀ hεJ).2.1
  obtain ⟨_,_,τ,g,hτ,hmodel,hconv,hlip,hlower,hcentre⟩ :=
    bnc05Compactness n hε₀ hLeft hWidth hSeq hLimit (hXcont ε₀ hεJ) rfl
      (fun ε he => ⟨(hGeom ε he).1,(hGeom ε he).2.1⟩) hSol hB hJets hCentre
  obtain ⟨G,hAgree,_,hModelK,hRegK,hLipK,hExactK,hLowK,hCentreK⟩ :=
    bnc05Extension n hε₀.1 hLeft hWidth hB hmodel hlip hlower hcentre
  have hSK : S ⊆ K := fun _ hp => ⟨hp.1,hp.2.1.le,hp.2.2.1,hp.2.2.2.le⟩
  have hnew : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ S → ∀ j,
      TendstoUniformlyOn (fun k => bnc05Jet (D (e (τ k))) (f (e (τ k)) j))
        (bnc05Jet K (G j)) atTop Q := by
    intro Q hQ hQS j
    apply (hconv Q hQ hQS j).congr_right
    intro p hp
    exact (bnc05_jet_congr (hAgree j) (hQS hp)).symm.trans
      (bnc05_jet_subset hSK (bnc05_open_polygon_uniqueDiff hLeft hWidth).2
        (Cext206.bn17_uniqueDiff hLeft hWidth) (hRegK j) (hQS hp))
  let εk := e ∘ τ
  have hklim : Tendsto εk atTop (𝓝 ε₀) := hLimit.comp hτ.tendsto_atTop
  have hm (k : ℕ) : εk k ∈ J₀ := hSeq (τ k)
  have hWithin := tendsto_nhdsWithin_iff.mpr ⟨hklim,Eventually.of_forall hm⟩
  have hPos (k : ℕ) : 0 < εk k := by
    have hh : ε₀/2 ≤ εk k := (hm k).1
    linarith [hε₀.1]
  have hkX : Tendsto (X ∘ εk) atTop (𝓝 (X ε₀)) := (hXcont ε₀ hεJ).tendsto.comp hWithin
  have hreg (k : ℕ) (j : Fin 3) : ContDiffOn ℝ 3 (f (εk k) j) (D (εk k)) := by
    have hs := hSol _ (hm k)
    fin_cases j
    · exact hs.2.2.1
    · exact hs.2.2.2.1.of_le (by norm_num)
    · exact hs.2.2.2.2.1
  have hU (k : ℕ) (j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ D (εk k)) :
      |partialU (D (εk k)) (f (εk k) j) p| ≤ B := by
    have hh := hGeom _ (hm k)
    obtain ⟨hΩ,hr,hφ⟩ := bnc05_jetDist_of_canonical_sum (Cext206.bn17_uniqueDiff hh.1 hh.2.1)
      (Cext206.bn17_mem_closure_interior hh.1 hh.2.1)
      (hreg k 0) (hreg k 1) (hreg k 2) (fun q hq => (hJets _ (hm k) q hq).1)
    fin_cases j
    · simpa [Loc4b.pd] using (hΩ.pd_zero true).zero p hp
    · simpa [Loc4b.pd] using (hr.pd_zero true).zero p hp
    · simpa [Loc4b.pd] using (hφ.pd_zero true).zero p hp
  have hValue (j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ S) :
      Tendsto (fun k => f (εk k) j p) atTop (𝓝 (G j p)) := by
    have hh := ((continuous_apply (0 : Fin 7)).tendsto _).comp
      ((hnew {p} isCompact_singleton (singleton_subset_iff.mpr hp) j).tendsto_at (mem_singleton p))
    simpa only [bnc05Jet,Function.comp_def,Matrix.cons_val_zero,εk] using hh
  have hCone (ξ : ℝ) (hξ : ξ ∈ Icc u (X ε₀)) : (u,ξ) ∈ P :=
    (hGeom ε₀ hεJ).2.2 ⟨hLeft.le,le_rfl,hξ.1,hξ.2⟩
  have hCones (k : ℕ) (ξ : ℝ) (hξ : ξ ∈ Icc (uEps (εk k)) (X (εk k))) :
      (uEps (εk k),ξ) ∈ P :=
    (hGeom _ (hm k)).2.2 ⟨(hGeom _ (hm k)).1.le,le_rfl,hξ.1,hξ.2⟩
  obtain ⟨_,hTop⟩ := bnc05Trace hε₀.1 hPos hklim hkX hLeft hWidth hBg hBgPositive hCone
    hCones (fun k j => (hreg k j).of_le (by norm_num)) (fun j => (hRegK j).continuousOn) hU
    (fun k j ξ hξ => hTrace _ (hm k) j ξ hξ) hValue
  exact ⟨τ,G,hτ,hnew,hModelK,fun j => ⟨hRegK j,hLipK j⟩,hExactK,hLowK,hCentreK,hTop⟩

end CriticalCollapse.FrontierBNC
