module

public import CriticalCollapse.Proofs.Upg277.StageTwoDatum
public import CriticalCollapse.Proofs.Upg277.StageTwoNormalized
public import CriticalCollapse.Proofs.Upg277.StageTwoPass

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull YClass Rs264 Rho254 Rho260 Core239 Loc4 GtCt14 ReadyD179 BdBondi
open SmallSet2.Unique

/-- Graph node GT-CT-CEXT#stage2: a cap A and MAIN centre C2 cap K2 are fixed before
the development and restart width. A sufficiently small eta has an
extended cone datum in Y, and CTX-VC produces a classical C2 regular
centre solution past (a,a), agreeing with D on the entire overlap.
Every geometric, Holder, gluing, inverse-chart and normalized-length
input is derived from the source PERS hypotheses. -/
theorem gtCtCext_stage2 (K M a L α : ℝ) (ha : 0 < a)
    (hα : 1/2 < α ∧ α < 1) :
    ∃ A : ℝ, 0 ≤ A ∧
    let K2 := Inv216.ballRadius α (5/2*A)
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a < 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      MemY α R d → yNorm α R d ≤ M → (a,a) ∉ D →
      centreTriangle 0 a \ {(a,a)} ⊆ D →
      LowerBounds K (centreTriangle 0 a \ {(a,a)}) D Ω r φ →
      ∃ eta ∈ Ioo 0 a, eta ≤ v0 Λ α A ∧ 2*eta ≤ vcEtaBar Λ α (K2+1) ∧
        ∃ eps0 : ℝ, 0 < eps0 ∧ a+eps0 < 2*R ∧
          MemY α (r (a-eta,a+eps0)) (coneDatum r φ (a-eta) (eta+eps0)) ∧
          ∃ eps ∈ Ioc 0 eps0, ∃ Ωn rn φn : ℝ × ℝ → ℝ,
            IsDoubleNullSolution 2 Λ (centreTriangle (a-eta) (a+eps)) Ωn rn φn ∧
            HasRegularCentreOn Λ (centreTriangle (a-eta) (a+eps)) centerLine Ωn rn ∧
            (∀ p ∈ D ∩ centreTriangle (a-eta) (a+eps),
              Ωn p=Ω p ∧ rn p=r p ∧ φn p=φ p) := by
  obtain ⟨A,hA,hData⟩ := Cxt273.gtCtCext_stage1_data K M a L α ha hα
  refine ⟨A,hA,?_⟩
  dsimp only
  intro Λ R d D Ω r φ hΛ hL haR hdev hd hNorm ho hfill hb
  let K2 := Inv216.ballRadius α (5/2*A)
  have hK2 : 1 ≤ K2 := Inv216.ballRadius_ge_one hα.1 (by positivity)
  have hv0 : 0 < v0 Λ α A := (gtCtMainRhoExtension_coreRun_nonneg Λ α hΛ hα A hA).1
  have hbar : 0 < vcEtaBar Λ α (K2+1) :=
    Pers251.gtCtPersL_jOpen_vcEtaBar_pos Λ α hα (by linarith)
  let eta := min (a/2) (min (v0 Λ α A) (vcEtaBar Λ α (K2+1)/2)) / 2
  have heta0 : 0 < eta := by dsimp [eta]; positivity
  have hetaA : eta < a := by
    have hh := min_le_left (a/2) (min (v0 Λ α A) (vcEtaBar Λ α (K2+1)/2))
    dsimp [eta]
    linarith
  have hetaW : eta ≤ v0 Λ α A := by
    have hh := (min_le_right (a/2) (min (v0 Λ α A) (vcEtaBar Λ α (K2+1)/2))).trans (min_le_left _ _)
    dsimp [eta]
    linarith
  have hetaB : 2*eta ≤ vcEtaBar Λ α (K2+1) := by
    have hh := (min_le_right (a/2) (min (v0 Λ α A) (vcEtaBar Λ α (K2+1)/2))).trans (min_le_right _ _)
    dsimp [eta]
    linarith
  have heta : eta ∈ Ioo 0 a := ⟨heta0,hetaA⟩
  obtain ⟨hYold,hNold,_⟩ := hData Λ R d D Ω r φ hΛ hL haR.le hdev hd hNorm ho hfill hb eta heta
  obtain ⟨eps0,heps0,hepsR,hS,hYfull⟩ :=
    gtCtCext_stage2_datum hΛ hdev hd hNorm hα haR ho hfill hb heta
  let ell := eta+eps0
  have hend : (a-eta)+ell=a+eps0 := by dsimp [ell]; ring
  have hS' : ∀ v ∈ Icc (a-eta) ((a-eta)+ell), (a-eta,v) ∈ D := by
    rw [hend]
    exact fun v hv => (hS v hv).1
  have hv' : ∀ v ∈ Icc (a-eta) ((a-eta)+ell), 0 < partialV D r (a-eta,v) := by
    rw [hend]
    exact fun v hv => (hS v hv).2
  have hYo : MemY α (r (a-eta,(a-eta)+eta)) (coneDatum r φ (a-eta) eta) := by
    simpa only [sub_add_cancel] using hYold
  have hNo : yNorm α (r (a-eta,(a-eta)+eta)) (coneDatum r φ (a-eta) eta) ≤ A := by
    simpa only [sub_add_cancel] using hNold
  have hYf : MemY α (r (a-eta,(a-eta)+ell)) (coneDatum r φ (a-eta) ell) := by
    simpa only [hend] using hYfull
  have hηell : eta < ell := by dsimp [ell]; linarith
  obtain ⟨theta,F,X,hθ,hθeta,hF,hκ,hX,hcone,hrend,hgap⟩ :=
    gtCtCext_stage2_normalized hdev hΛ hα heta0 hηell hetaW hS' hv' hYo hNo
  have hsmall : theta ≤ vcEtaBar Λ α (kappa2 0 theta F+1) := by
    have hκ1 : 1 ≤ kappa2 0 theta F := le_max_left _ _
    exact hθeta.trans (hetaB.trans (Pers251.gtCtPersL_jOpen_vcEtaBar_anti Λ α hα
      (by linarith) (by change kappa2 0 theta F+1 ≤ Inv216.ballRadius α (5/2*A)+1; linarith)))
  obtain ⟨eps,heps,hepsle,Ωn,rn,φn,hs,hc,heq⟩ := gtCtCext_stage2_pass_of_normalized
    hdev hΛ hα heta0 hηell hS' hv' hYf hθ hF hX hcone hrend hgap hsmall
  have heps0le : eps ≤ eps0 := by dsimp [ell] at hepsle; linarith
  have hfinal : (a-eta)+eta+eps=a+eps := by ring
  refine ⟨eta,heta,hetaW,hetaB,eps0,heps0,hepsR,hYfull,eps,⟨heps,heps0le⟩,Ωn,rn,φn,?_⟩
  simpa only [hfinal] using And.intro hs (And.intro hc heq)

end CriticalCollapse.Upg277
