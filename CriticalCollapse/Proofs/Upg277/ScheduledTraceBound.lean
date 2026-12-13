module

public import CriticalCollapse.Proofs.Upg277.IntervalTopJetsBound
public import CriticalCollapse.Proofs.Upg277.OldTraceUniform
public import CriticalCollapse.Proofs.Upg277.RestartGlueBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass ZClass BdBondi CextO2 CextO3 Cxt273
open scoped ENNReal

/-- Graph node C3-UPG(iv), actual full physical restart trace
(619–622): the old Y3 bound and quantitative far
tracked input produce the whole physical Y3 norm, including cross-overlap
pairs. PERS supplies its low norm internally. Only the actual far C3
and numerical far estimate remain as separate predecessor inputs. -/
theorem c3Upg_scheduledTrace_y3Norm_of_far_inputs
    {Λ R a α K M τ eta l0 C P Q : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : MemY3 α R d)
    (hNorm : yNorm α R d ≤ M) (hα : 1/2 < α ∧ α < 1)
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hη : 0 < eta) (hητ : eta ≤ τ) (hτa : τ < a)
    (hstep : eta=l0/4) (hD : centreTriangle 0 a ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hTop : ∀ t ∈ Ioc 0 a, truncatedTopTwo α t Ω r φ ≤ ENNReal.ofReal C)
    (hφ : ContDiffOn ℝ 3 φ (centreTriangle 0 τ))
    (hp : c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) ≤ ENNReal.ofReal P)
    (hFar : ContDiffOn ℝ 3 φ (c3RestartFar a τ eta l0))
    (hq : c3xWeightedDerivativeSize 3 α (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT φ) ≤ ENNReal.ofReal Q) :
    let u := τ-eta
    let l := min a (u+2*l0)-u
    let B0 := 4*(M+a*K+K+2*C)
    let A := B0+2*B0/eta+8*P*eta^(α-1/2)+(181/100)*P
    let H := 8*((eta/4)^(-(1/2:ℝ))+(eta/8)^(-(1/2:ℝ)))*Q
    let B := B0+2*B0/(l-eta/2)+H*(l-eta/2)^α
    MemY3 α l (fun x => φ (u,u+x)) ∧
      y3Norm α l (fun x => φ (u,u+x)) ≤
        max A B+max A (l^(1/2:ℝ)*H)+2*l^(1/2:ℝ)*(eta-eta/2)^(-α)*max A B := by
  dsimp only
  let u := τ-eta
  let t := min a (u+2*l0)
  let l := t-u
  let f := fun x => φ (u,u+x)
  let B0 := 4*(M+a*K+K+2*C)
  let A := B0+2*B0/eta+8*P*eta^(α-1/2)+(181/100)*P
  let H := 8*((eta/4)^(-(1/2:ℝ))+(eta/8)^(-(1/2:ℝ)))*Q
  let B := B0+2*B0/(l-eta/2)+H*(l-eta/2)^α
  have hM : 0 ≤ M := yNorm_nonneg.trans hNorm
  have hτ : 0 < τ := hη.trans_le hητ
  have hut : τ < t := by dsimp [t,u]; apply lt_min hτa; linarith
  have hta : t ≤ a := min_le_left _ _
  have hl : eta < l := by dsimp [l,u]; linarith
  have ht0 : 0 < t := hτ.trans hut
  have hgap : 0 < l-eta/2 := by linarith
  have hsub : centreTriangle 0 t ⊆ lowerRegion a D := by
    intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.trans hta,hD ⟨hp.1,hp.2.1,hp.2.2.trans hta⟩⟩
  obtain ⟨hold,hNold⟩ := c3Upg_oldTrace_y3Norm_uniform hdev hd hNorm hα hK ha hη hητ hτa hD hb hC hP
    (hTop τ ⟨hτ,hτa.le⟩) hφ hp
  obtain ⟨hYlow,hNlow⟩ := Pers270.ctxPers_modelDatum hdev hb (gtCtY1_c3_mem hd.1 α hα.2)
    hNorm hα hK ha ht0 hsub hC (hTop t ⟨ht0,hta⟩)
    (show u ∈ Ico 0 t from ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩)
  let γ : ℝ → ℝ × ℝ := fun x => (x/2,u+x/2)
  have hγ : ∀ x, HasDerivAt γ (1/2,1/2) x := by
    intro x
    convert ((hasDerivAt_id x).div_const 2).prodMk
      ((hasDerivAt_const x u).add ((hasDerivAt_id x).div_const 2)) using 1 <;> norm_num [γ]
  have he (x : ℝ) : rhoTInv (γ x) = (u,u+x) := by
    dsimp [rhoTInv,γ]
    ext <;> dsimp <;> ring
  have hmap : MapsTo γ (Icc (eta/2) l) (rhoTDomain (c3RestartFar a τ eta l0)) := by
    intro x hx
    change rhoTInv (γ x) ∈ c3RestartFar a τ eta l0
    rw [he]
    exact ⟨⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩,
      by dsimp [u]; linarith [hx.1],by change u+x ≤ t; dsimp [l] at hx; linarith [hx.2]⟩
  have hu : 0 < τ-eta+eta/4 := by linarith
  have hv : τ-eta/2 < min a (τ-eta+2*l0) := by apply lt_min <;> linarith
  have hud : UniqueDiffOn ℝ (rhoTDomain (c3RestartFar a τ eta l0)) :=
    uniqueDiffOn_rhoTDomain ((uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv))
  have hγlip : ∀ x ∈ Icc (eta/2) l, ∀ y ∈ Icc (eta/2) l, zDist (γ x) (γ y) ≤ |x-y| := by
    intro x _ y _
    dsimp [zDist,γ]
    apply Real.sqrt_le_iff.mpr
    exact ⟨abs_nonneg _,by nlinarith [sq_abs (x-y)]⟩
  have hfun : pullbackRhoT φ ∘ γ = f := by
    funext x
    change φ (rhoTInv (γ x)) = φ (u,u+x)
    rw [he]
  have hFarF : ContDiffOn ℝ 3 f (Icc (eta/2) l) := by
    rw [← hfun]
    exact (contDiffOn_pullbackRhoT hFar).comp (by fun_prop) hmap
  have hh := affine_trace_weighted_le (by linarith : eta/2 < l) hud (contDiffOn_pullbackRhoT hFar)
    hγ hmap (by norm_num) (by norm_num) (by linarith only [hα.1]) (by positivity : 0 < eta/4)
    (fun x hx => by dsimp [γ]; linarith [hx.1]) hγlip (hq.trans_lt ENNReal.ofReal_lt_top)
  rw [hfun] at hh
  simp only [show eta/4/2=eta/8 by ring,show (2:ℝ)^3=8 by norm_num] at hh
  have hHol : holderSemi1 α (Icc (eta/2) l) (iteratedDerivWithin 3 f (Icc (eta/2) l)) ≤ ENNReal.ofReal H := by
    apply (hh.trans (mul_le_mul_of_nonneg_left hq (by positivity))).trans_eq
    rw [← ENNReal.ofReal_mul (by positivity)]
  have hLow : ckNorm 2 l f ≤ B0 := (le_add_of_nonneg_right ySemi_nonneg).trans hNlow
  have hJets := c3Upg_farTrace_jets_le (by positivity : 0 < eta/2) (by linarith : eta/2 < l)
    (by linarith only [hα.1]) (by dsimp [B0]; positivity) (by dsimp [H]; positivity) hYlow.1 hLow hFarF hHol
  exact c3Upg_restartDatum_glue_norm_le hα (by positivity : 0 < eta/2) (by linarith) hl.le
    (by positivity) (by positivity) (by positivity)
    hold hNold hFarF hJets hHol

end CriticalCollapse.Upg277
