module

public import CriticalCollapse.Proofs.Cxt273.ConeClosure
public import CriticalCollapse.Proofs.Cxt273.StageOneRestart

@[expose] public section
namespace CriticalCollapse.Cxt273
open GtCt14 SmallSet2.Unique
open Set CentreExt YClass DoubleNull Rs264 Rho254 Core239 Loc4 CextO2 BdBondi

/-- Graph node GT-CT-CEXT#stage1: one induced-data cap and one MAIN centre C2
bound are fixed before the fields and eta. Every eligible segment has
this Y bound and the source expansion lower bound; MAIN covers the
closed restart triangle, including the missing centre point, and agrees
with the old solution. Its centre-normalized trace is explicitly the
MAIN trace after the two cone charts, with the eta-independent C2 bound. -/
theorem gtCtCext_stage1 (K M a L α : ℝ) (ha : 0 < a)
    (hα : 1/2 < α ∧ α < 1) :
    ∃ A : ℝ, 0 ≤ A ∧
      let K2 := Inv216.ballRadius α (5/2*A)
      ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
        MemY α R d → yNorm α R d ≤ M →
        (a,a) ∉ D → centreTriangle 0 a \ {(a,a)} ⊆ D →
        LowerBounds K (centreTriangle 0 a \ {(a,a)}) D Ω r φ →
        ∀ eta ∈ Ioo 0 a, eta ≤ v0 Λ α A →
          MemY α (r (a-eta,a)) (coneDatum r φ (a-eta) eta) ∧
          yNorm α (r (a-eta,a)) (coneDatum r φ (a-eta) eta) ≤ A ∧
          (∀ v ∈ Icc (a-eta) a, K⁻¹ ≤ partialV D r (a-eta,v)) ∧
          let δ := deltaStar Λ α (5/2*A)
          ∃ (F : ℝ → ℝ) (X : Triple),
            F ∈ traceBall (α-1/2) δ K2 (coneDatum r φ (a-eta) eta 0) ∧
            ckNorm 2 δ F ≤ K2 ∧ X ∈ classUJ Λ F 0 δ ∧
            let H := fun s => 2*toNullField X.1 (0,s)
            let g := Function.invFunOn H (Icc 0 δ)
            IsIncrDiffeoOn 3 H g (Icc 0 δ) (H '' Icc 0 δ) ∧ H 0 = 0 ∧
            ∃ Ωn rn φn : ℝ × ℝ → ℝ,
              IsDoubleNullSolution 2 Λ (centreTriangle (a-eta) a) Ωn rn φn ∧
              HasRegularCentreOn Λ (centreTriangle (a-eta) a) centerLine Ωn rn ∧
              (∀ p ∈ D ∩ centreTriangle (a-eta) a,
                Ωn p = Ω p ∧ rn p = r p ∧ φn p = φ p) ∧
              (∀ t ∈ Icc (a-eta) a,
                g (2*r (a-eta,t)) ∈ Icc 0 δ ∧
                φn (t,t) = F (g (2*r (a-eta,t)))) := by
  obtain ⟨A,hA,hdata⟩ := gtCtCext_stage1_data K M a L α ha hα
  refine ⟨A,hA,?_⟩
  dsimp only
  intro Λ R d D Ω r φ hΛ hL haR hdev hd hNorm ho hfill hb eta heta hwidth
  obtain ⟨hY,hYN,hv⟩ := hdata Λ R d D Ω r φ hΛ hL haR hdev hd hNorm ho hfill hb eta heta
  refine ⟨hY,hYN,hv,?_⟩
  have hseg (v : ℝ) (hv' : v ∈ Icc (a-eta) (a-eta+eta)) :
      (a-eta,v) ∈ centreTriangle 0 a \ {(a,a)} := by
    refine ⟨⟨by linarith only [heta.2],hv'.1,by linarith only [hv'.2]⟩,?_⟩
    intro he
    have he' := congrArg Prod.fst he
    dsimp at he'
    linarith only [he',heta.1]
  have hKpos : 0 < K := by
    have hp := hseg (a-eta) ⟨le_rfl,by linarith only [heta.1]⟩
    exact (hdev.2.2.2.2.2.1.2.2.2.2.2.1 _ (hfill hp)).trans_le (hb.lapseUpper _ hp)
  have hv' : ∀ v ∈ Icc (a-eta) (a-eta+eta), 0 < partialV D r (a-eta,v) := by
    intro v hv''
    exact (inv_pos.mpr hKpos).trans_le (hb.radiusVLower _ (hseg v hv''))
  have hY' : MemY α (r (a-eta,a-eta+eta)) (coneDatum r φ (a-eta) eta) := by
    simpa only [sub_add_cancel] using hY
  have hYN' : yNorm α (r (a-eta,a-eta+eta)) (coneDatum r φ (a-eta) eta) ≤ A := by
    simpa only [sub_add_cancel] using hYN
  obtain ⟨F,X,hF,hX,hH,hH0,Ωn,rn,φn,hs,hc,heq,htrace⟩ :=
    gtCtCext_stage1_restart hdev hΛ hα heta.1 hwidth
      (fun v hv'' => hfill (hseg v hv'')) hv' hY' hYN'
  refine ⟨F,X,hF,?_,hX,hH,hH0,Ωn,rn,φn,?_,?_,?_,?_⟩
  · exact (le_add_of_nonneg_right Inv216.norm_two_nonneg_holder).trans hF.2.2
  · simpa only [sub_add_cancel] using hs
  · simpa only [sub_add_cancel] using hc
  · simpa only [sub_add_cancel] using heq
  · simpa only [sub_add_cancel] using htrace

end CriticalCollapse.Cxt273
