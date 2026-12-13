module

public import CriticalCollapse.Proofs.BnChainD.ClampedLeftTriangles
public import CriticalCollapse.Proofs.Core239.Translation
public import CriticalCollapse.Proofs.GtCt14e.Main

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Elem Loc4 GtCt14 Gcc258 Bnc238 BnChainC Core239 CentreExt

/-- Graph node BNC09-06.
Two admissible source triangles of the same width can be compared in
normalized coordinates with a stability constant fixed on the parameter window. -/
theorem bnc0906_paired_sigma_dist
    {q Λ a εa εb ε₂ εStar δ : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (ha : |a| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 a) ε₂ εStar P))
    (hδ : 0 < δ) (hwidth : δ ≤ bncLeftWidth q Λ a εa εb) :
    let X := fun ε s => shiftTriple s (bncSigma Λ (bncCentreDatum q ε) s δ)
    let C := 2*(2*bncFamilyRadius q Λ εa+1)
    ∀ ε ε', ε ∈ Icc εa εb → ε' ∈ Icc εa εb →
      ∀ s t, a ≤ s → s+δ ≤ uEps ε → a ≤ t → t+δ ≤ uEps ε' →
      TripleDist (deltaJ 0 δ) (X ε s) (X ε' t)
        (C * fC2Norm 0 δ (fun u => bncCentreDatum q ε (s+u) - bncCentreDatum q ε' (t+u))) := by
  intro X C
  let M := bncFamilyRadius q Λ εa
  let F := fun ε s t => bncCentreDatum q ε (s+t)
  have hw := hwidth.trans (min_le_left _ _)
  have hM : 4*(1+|Λ|) ≤ M := by dsimp [M,bncFamilyRadius]; nlinarith [sq_nonneg (bncA2 q εa)]
  obtain ⟨_,_,hGT⟩ := GtCt14e.gtCt14 Λ hΛ M hM
  have hδ14 : δ ≤ delta14 M := hw.trans (min_le_left _ _)
  obtain ⟨S,hSol,_⟩ := hGT 0 δ hδ hδ14
  have hfamily (ε : ℝ) (hε : ε ∈ Icc εa εb) (s : ℝ) (hs : a ≤ s) (htop : s+δ ≤ uEps ε) :
      ContDiffOn ℝ 2 (F ε s) (Icc 0 (0+δ)) ∧
      4*(1+|Λ|+fC2Norm 0 δ (F ε s)^2) ≤ M ∧ X ε s ∈ classUJ Λ (F ε s) 0 δ := by
    have hεpos := (hJ hε).1
    obtain ⟨hF,hnorm,_⟩ := bnc0901S_datumBounds hq hε hJ ha hδ hs
      (by linarith [uEps_neg hεpos])
    have hmap : MapsTo (fun t : ℝ => s+t) (Icc 0 δ) (Icc (s) (s+δ)) :=
      fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
    refine ⟨?_,?_,?_⟩
    · rw [zero_add]
      change ContDiffOn ℝ 2 (bncCentreDatum q ε ∘ (fun t : ℝ => s+t)) (Icc 0 δ)
      exact (hF.comp (contDiffOn_const.add contDiffOn_id) hmap).of_le (by norm_num)
    · change 4*(1+|Λ|+fC2Norm 0 δ (fun t => bncCentreDatum q ε (s+t))^2) ≤ M
      rw [fC2Norm_shift]
      dsimp [M,bncFamilyRadius]
      linarith [pow_le_pow_left₀ (fC2Norm_nonneg _ _ _) hnorm 2]
    · simpa only [sub_self] using classUJ_shift (s := s) hδ
        (bnc0901S_sigma_spec hΛ hδ hw hF hnorm).1
  intro ε ε' hε hε' s t hs hsTop ht htTop
  have H := hfamily ε hε s hs hsTop
  have H' := hfamily ε' hε' t ht htTop
  have hS := hSol (F ε s) H.1 H.2.1
  have hS' := hSol (F ε' t) H'.1 H'.2.1
  have h := gtCt14_fixedPoint_lipschitz hδ hδ14 H.1 H'.1 H.2.1 H'.2.1
    hS.1 hS'.1 hS.2.1 hS'.2.1
  have e := hS.2.2.2.1 _ H.2.2
  have e' := hS'.2.2.2.1 _ H'.2.2
  exact ⟨h.1.congr e.1.symm e'.1.symm,
    h.2.1.congr e.2.1.symm e'.2.1.symm, h.2.2.congr e.2.2.symm e'.2.2.symm⟩

/-- Graph node BNC09-06.
GT-CT-14 compares the normalized solution jets uniformly on the paired
triangles that contain a fixed substrip point and its clamped counterpart. -/
theorem bnc0906_clamped_left_sigma_uniform
    {q Λ a εa εb ε₂ εStar ε₀ d δ : ℝ} {P : ℝ → Prop} {εn : ℕ → ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (ha : |a| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 a) ε₂ εStar P))
    (hε₀ : ε₀ ∈ Icc εa εb) (hmem : ∀ k, εn k ∈ Icc εa εb)
    (hl : Tendsto εn atTop (𝓝 ε₀)) (hd : 0 < d) (hδ : 0 < δ)
    (hw : δ ≤ bncLeftWidth q Λ a εa εb) :
    let L := leftStrip a (uEps ε₀) δ ∩ {p | p.1 ≤ uEps ε₀-d/2}
    let s := fun ε (p : ℝ × ℝ) => min p.1 (uEps ε-δ)
    let X := fun ε p => shiftTriple (s ε p) (bncSigma Λ (bncCentreDatum q ε) (s ε p) δ)
    ∀ η > 0, ∀ᶠ k in atTop, ∀ p ∈ L, TripleDist (deltaJ 0 δ) (X (εn k) p) (X ε₀ p) η := by
  intro L s X η hη
  let C := 2*(2*bncFamilyRadius q Λ εa+1)
  have hC : 0 < C := by dsimp [C,bncFamilyRadius]; positivity
  have hεa := (bnc0901S_compact_upper (hε₀.1.trans hε₀.2) hJ).1
  have hw' := hw.trans (min_le_right _ _)
  filter_upwards [bnc0906_clamped_left_triangles hεa hε₀ hd hw' hmem hl,
    bnc0906_clamped_left_centre_norm (q := q) hεa hε₀ hd hδ hw' hmem hl
      (η/C) (div_pos hη hC)] with k hgeo hnorm p hp
  obtain ⟨hs,hsTop,ht,htTop,_,_,_,_⟩ := hgeo p hp
  have H := bnc0906_paired_sigma_dist hq hΛ ha hJ hδ hw
    (εn k) ε₀ (hmem k) hε₀ (s (εn k) p) (s ε₀ p) hs hsTop ht htTop
  have hbound : C * fC2Norm 0 δ (fun u => bncCentreDatum q (εn k) (s (εn k) p+u) -
      bncCentreDatum q ε₀ (s ε₀ p+u)) ≤ η := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hC).mp (hnorm p hp)).le
  exact ⟨H.1.mono hbound,H.2.1.mono hbound,H.2.2.mono hbound⟩

end CriticalCollapse.BnChainD
