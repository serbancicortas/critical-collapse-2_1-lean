module

public import CriticalCollapse.Proofs.BnChainC.CanonicalFullEstimate
public import CriticalCollapse.Proofs.BnChainC.CanonicalOneSidedOutgoing

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology B0 B0x287 BnChainA BnChainB BnChainC Bnc181
  B03265 DoubleNull Elem Gcc258 Geom GGGou2 NCData

/-- BN-05f for the compactness input of.
Apply the full BNC-D conclusion on the retained chart. Its first-order
rows suffice for the read-only BN-05f construction, so its existential
clearance does not restrict the later compactness or interpolation
window. The conclusion retains the reciprocal and chart-norm bounds. -/
theorem bn05f_at_retained_cutoff_of_full_bncD {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ εa εb ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hu1 : |uIn| < 1) (hV0 : 0 < V0)
    (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P))
    {Ω2 rbg φbg : ℝ × ℝ → ℝ}
    (hbg :
    IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 rbg φbg ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, rbg (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 rbg (u,b0VGamma n u)=0 ∧
        φbg (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) rbg (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2)
    (hExterior : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rbg p ∧
      0 < κ/4*|p.1|^(b0c n^2+2))
    (hCurveCone :
      let U := ((2 : ℝ)^(33/20 : ℝ)*curveCoeffEps (b0c n) Λ 0)^(-4/7 : ℝ)
      uIn ∈ Ico (-(min 1 U)) 0)
    (hCurveRange :
      εb ≤ min (1/16) (1/(16*(1+|Real.log |Λ| / Real.log 4|))))
    {W : ℝ} (hW : 0 < W)
    (hWidth : ∀ ε ∈ Icc εa εb, W ≤ bnTildeV n uIn V0 Ω2 rbg ε V0) :
    ∀ {κ₁ : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ} {Dmax : ℝ → Set (ℝ × ℝ)},
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 rbg ε) (Icc 0 V0) W
    let Oold := fun e => bnc09PhysicalConeLapse n uIn V0 e Ω2 rbg
    let chart := bnc01CommonCoordinate n (uEps εa/4)
    let X := chart ∘ Vcut
    let Jv := fun e => Icc (b0VGamma n (uEps e)) (Vcut e)
    let toXi := fun (p : ℝ × ℝ) => (p.1,chart p.2)
    let D := fun e => bnc04Domain uIn (uEps e) (X e)
    let Dv := fun e => (Icc uIn (uEps e) ×ˢ Jv e) ∩ toXi ⁻¹' D e
    let Ωv := fun e (p : ℝ × ℝ) => Ω e (toXi p) * derivWithin chart (Jv e) p.2
    let rv := fun e p => r e (toXi p)
    let φv := fun e p => φ e (toXi p)
    let cone := fun e => {p : ℝ × ℝ | p.1 = uEps e ∧ p.2 ∈ Icc (uEps e) (X e)}
    let initialXi := fun e => {p ∈ D e | p.1=uIn}
    let initialV := fun e => {p ∈ Dv e | p.1=uIn}
    let inv := fun e => Function.invFunOn chart (Icc (b0VGamma n (uEps e)) (Vcut e))
    let Ωd := fun e (p : ℝ × ℝ) =>
      derivWithin (inv e) (Icc (uEps e) (X e)) p.2 * Oold e (inv e p.2)
    let rd := fun e (p : ℝ × ℝ) => rbg (uEps e,inv e p.2)
    let φd := fun e (p : ℝ × ℝ) => (1-e)*φbg (uEps e,inv e p.2)
    ∀ (_hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      D ε ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(Elem.b0c n)*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)),

    let J := Icc εa εb
    let S := fun i ε => bncdClosedPiece n Λ uIn (uEps εa/4) ε (X ε) i
    let ω := fun ε p => Real.log (Ω ε p)
    ∀ (_hBncD : (∃ δ > 0, (∃ K > 0, ∀ ε ∈ J, ∀ i : Fin 6, i.val < 4 → ∀ p ∈ S i ε,
        K⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ K ∧ 0 ≤ r ε p ∧ r ε p ≤ K ∧ |φ ε p| ≤ K ∧
        ∀ f ∈ [r ε,φ ε,ω ε,Ω ε],
          (|partialU (S i ε) f p| + |partialV (S i ε) f p| ≤ K) ∧
          (δ ≤ p.2-p.1 →
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (S i ε))^[j] f) p| ≤ K) ∧
            (∀ j : ℕ, j ≤ 2 → |partialU (S i ε) ((partialV (S i ε))^[j] f) p| ≤ K))) ∧
      (∃ K > 0, ∀ ε ∈ J, ∀ i : Fin 6, ∀ p ∈ S i ε,
        K⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ K ∧ 0 ≤ r ε p ∧ r ε p ≤ K ∧ |φ ε p| ≤ K ∧
        (∀ f ∈ [r ε,φ ε,ω ε,Ω ε],
          (|partialU (S i ε) f p| + |partialV (S i ε) f p| ≤ K) ∧
          (δ ≤ p.2-p.1 →
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (S i ε))^[j] f) p| ≤ K) ∧
            (∀ j : ℕ, j ≤ 2 → |partialU (S i ε) ((partialV (S i ε))^[j] f) p| ≤ K))) ∧
        (4 ≤ i.val → |((partialV (S i ε))^[3] (ω ε)) p| ≤ K))) ∧
      AntitoneOn (fun U : ℝ => U^(-20 : ℝ)) (Ioi 0) ∧
      (∀ ε ∈ J, |uEps ε|^(-20 : ℝ) ≤ (2 : ℝ)^(20/εa) ∧
        ∀ U, |uEps ε| ≤ U → U⁻¹ ≤ (2 : ℝ)^(1/εa) ∧
          U^(-(1/2 : ℝ)) ≤ (2 : ℝ)^(1/(2*εa)))),
    ∃ B > 0,
      (∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
      (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
        (|((partialU (D ε))^[i] ((partialV (D ε))^[j] (Ω ε))) p| +
         |((partialU (D ε))^[i] ((partialV (D ε))^[j] (r ε))) p| +
         |((partialU (D ε))^[i] ((partialV (D ε))^[j] (φ ε))) p|)) ≤ B ∧
      B⁻¹ ≤ Ω ε p ∧ B⁻¹ ≤ partialV (D ε) (r ε) p) ∧
      ∀ ε ∈ Icc εa εb,
        YClass.ckNorm 4 V0 (bnTildeV n uIn V0 Ω2 rbg ε) +
          YClass.ckNorm 4 (bnTildeV n uIn V0 Ω2 rbg ε V0)
            (Function.invFunOn (bnTildeV n uIn V0 Ω2 rbg ε) (Icc 0 V0)) ≤ B := by
  intro κ₁ Ω r φ Dmax Vcut Oold chart X Jv toXi D Dv Ωv rv φv cone initialXi initialV inv Ωd rd φd
    hBn05 J pieces ω hBncD
  have hfull := hBn05
  obtain ⟨_,_,hFamily⟩ := hBn05
  obtain ⟨hea,heb⟩ := bnc0901S_compact_upper hab hJ
  have hSmall : -1 < uIn := by linarith [neg_abs_le uIn]
  have hCone : εb < eps1 uIn := by
    have h := (hJ ⟨hab,le_rfl⟩).2
    unfold bncFamilyCutoff at h
    exact h.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hLeft (ε : ℝ) (he : ε ∈ J) : uIn < uEps ε :=
    ((bn01_between_iff huIn hSmall (hea.trans_le he.1)).mpr (he.2.trans_lt hCone)).1
  have hCentre (ε : ℝ) (he : ε ∈ J) : uEps ε ∈ Ico uIn 0 :=
    ⟨(hLeft ε he).le,uEps_neg (hea.trans_le he.1)⟩
  have hOrder (ε : ℝ) (he : ε ∈ J) :
      |uIn| < (curveCoeffEps (b0c n) Λ ε)^(-(1 / ((cEps (b0c n) ε)^2+1))) :=
    ((bncdThm_order_from_reviewed_curve_cutoff hn hΛ).2.2 uIn hCurveCone ε
      ⟨(hJ he).1,he.2.trans hCurveRange⟩ (hCentre ε he).1).1
  obtain ⟨hCut,_⟩ := bncdR_actual_cutoff_continuous hab hea hV0 hW.le hCentre hbg.1
    (fun p hp => (hExterior p hp).2.trans_le (hExterior p hp).1) hWidth
  have hGeo (ε : ℝ) (he : ε ∈ J) : uIn < uEps ε ∧ uEps ε < X ε :=
    ⟨hLeft ε he,bncdThm_common_cut_after_centre (by omega : 1 ≤ n) hea he.1 (hCut he).1⟩
  have hSol (ε : ℝ) (he : ε ∈ J) : IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) :=
    (hFamily ε ⟨(hJ he).1,(hJ he).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩).2.1
  have hStar : uEps εa/4 < 0 := by linarith [uEps_neg hea]
  have lowerRows (K : ℝ) (hK : 0 < K) (ε : ℝ) (i : Fin 6) (p : ℝ × ℝ)
      (h : K⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ K ∧ 0 ≤ r ε p ∧ r ε p ≤ K ∧ |φ ε p| ≤ K ∧
        ∀ f ∈ [r ε,φ ε,ω ε,Ω ε],
          |partialU (pieces i ε) f p|+|partialV (pieces i ε) f p| ≤ K) :
      (4*K)⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ 4*K ∧ 0 ≤ r ε p ∧ r ε p ≤ 4*K ∧
        |partialV (pieces i ε) (r ε) p| + |partialV (pieces i ε) (φ ε) p| +
          |partialV (pieces i ε) (ω ε) p| + |φ ε p| ≤ 4*K := by
    obtain ⟨hΩlo,hΩhi,hr0,hrhi,hφ,rows⟩ := h
    have hK' : K ≤ 4*K := by linarith
    have row (f : ℝ × ℝ → ℝ) (hf : f ∈ [r ε,φ ε,ω ε,Ω ε]) :
        |partialV (pieces i ε) f p| ≤ K := by
      linarith [rows f hf,abs_nonneg (partialU (pieces i ε) f p)]
    exact ⟨(inv_anti₀ hK hK').trans hΩlo,hΩhi.trans hK',hr0,hrhi.trans hK',
      by linarith [row (r ε) (by simp),row (φ ε) (by simp),row (ω ε) (by simp)]⟩
  obtain ⟨⟨δ,hδ,⟨K₁,hK₁,early⟩,⟨K₂,hK₂,global⟩⟩,_,_⟩ := hBncD
  have h1 (ε : ℝ) (he : ε ∈ J) (i : Fin 6) (hi : i.val < 4) (p : ℝ × ℝ)
      (hp : p ∈ pieces i ε) :
      (4*K₁)⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ 4*K₁ ∧ 0 ≤ r ε p ∧ r ε p ≤ 4*K₁ ∧
        |partialV (pieces i ε) (r ε) p| + |partialV (pieces i ε) (φ ε) p| +
          |partialV (pieces i ε) (ω ε) p| + |φ ε p| ≤ 4*K₁ := by
    obtain ⟨hlo,hhi,hr0,hr,hφ,rows⟩ := early ε he i hi p hp
    exact lowerRows K₁ hK₁ ε i p ⟨hlo,hhi,hr0,hr,hφ,fun f hf => (rows f hf).1⟩
  have h2 (ε : ℝ) (he : ε ∈ J) (i : Fin 6) (p : ℝ × ℝ) (hp : p ∈ pieces i ε) :
      (4*K₂)⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ 4*K₂ ∧ 0 ≤ r ε p ∧ r ε p ≤ 4*K₂ ∧
        |partialV (pieces i ε) (r ε) p| + |partialV (pieces i ε) (φ ε) p| +
          |partialV (pieces i ε) (ω ε) p| + |φ ε p| ≤ 4*K₂ := by
    obtain ⟨hlo,hhi,hr0,hr,hφ,rows,_⟩ := global ε he i p hp
    exact lowerRows K₂ hK₂ ε i p ⟨hlo,hhi,hr0,hr,hφ,fun f hf => (rows f hf).1⟩
  have hAmbient := bncdZ_ambient_of_closed_pieces (X := X) hn hΛ hStar
    (fun ε he => ⟨(hJ he).1,he.2.trans_lt heb⟩) hGeo hSol
    (H5 := True) (H6 := True) ⟨⟨4*K₁,by positivity,fun i hi ε he p hp => h1 ε he i hi p hp⟩,
      fun _ _ => ⟨4*K₂,by positivity,h2⟩⟩ trivial trivial
  exact bn05f_at_actual_cutoff_of_inputs hn hΛ huIn hu1 hV0 hab hJ hbg hExterior hOrder hW hWidth
    (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ) (by
      obtain ⟨c₀,hc₀,hfamily⟩ := hfull
      exact ⟨c₀,hc₀,fun ε hε => (hfamily ε hε).2⟩) (H5 := True) (H6 := True)
    ⟨⟨4*K₁,by positivity,fun i hi ε he p hp => h1 ε he i hi p hp⟩,fun _ _ => hAmbient⟩ trivial trivial

end CriticalCollapse.BnChainD
