module

public import CriticalCollapse.Proofs.Upg277.FarLowJets
public import CriticalCollapse.Proofs.Upg277.FarHolderExponents
public import CriticalCollapse.Proofs.Cxt273.FarRectangle
public import CriticalCollapse.Proofs.GtChain176.Coordinates
public import CriticalCollapse.Proofs.CextO.TopTwo

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b CextO2 CextO3 BdBondi CtxHol ZClass GtChain176
open scoped ENNReal

/-- Graph node C3-UPG(iv), quantitative far weight (619–622): fixed radial and diameter bounds convert the alpha
Holder derivative size into the combined weighted tracked size. -/
theorem weightedSize_le_holderSize {S : Set (ℝ × ℝ)} {n : ℕ} {α d w : ℝ}
    {f : ℝ × ℝ → ℝ}
    (hd : ∀ x ∈ S, ∀ y ∈ S, zDist x y ≤ d) (hw : ∀ x ∈ S, x.1 ≤ w) :
    c3xWeightedDerivativeSize n α S f ≤
      ENNReal.ofReal (1+Real.sqrt d+Real.sqrt w)*c3xHolderDerivativeSize n α S f := by
  apply iSup_le
  intro v
  exact (zSemi_le_holderSemi hd hw).trans (mul_le_mul_of_nonneg_left
    (le_iSup (fun e : Fin n → Bool => holderSemi α S ((List.ofFn e).foldr (fun b g => pd S b g) f)) v) (by positivity))

/-- Graph node C3-UPG(iv), actual far tracked estimate after its edge
producers (615,619–622): source low constants
supply all interior low jets; numerical physical edge caps E then yield
an affine bound for the actual rho-t scalar-third/radius-fourth/lapse-third
sum. The constant is fixed before the fields and restart time. -/
theorem c3Upg_far_tracked_of_edge_caps (K M a L α eta C : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1)
    (hη : 0 < eta) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧
    ∀ (Λ R τ l0 : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      |Λ|=L → eta ≤ τ → τ<a → eta=l0/4 → a ≤ 2*R →
      IsDevelopment 2 Λ R d D Ω r φ → YClass.MemY3 α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C →
      ContDiffOn ℝ 3 Ω (centreTriangle 0 τ) ∧ ContDiffOn ℝ 4 r (centreTriangle 0 τ) ∧ ContDiffOn ℝ 3 φ (centreTriangle 0 τ) →
      c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) < ⊤ →
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) < ⊤ →
      c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤ →
      let uB := τ-eta+eta/4
      let vB := τ-eta/2
      let vT := min a (τ-eta+2*l0)
      let Iu := Icc 0 uB
      let Iv := Icc vB vT
      ∀ E : ℝ, 0 ≤ E →
      (∀ u ∈ Iu, |iteratedDerivWithin 3 (fun u => φ (u,vB)) Iu u| ≤ E) →
      (∀ v ∈ Iv, |iteratedDerivWithin 3 (fun v => φ (0,v)) Iv v| ≤ E) →
      (∀ u ∈ Iu, |iteratedDerivWithin 3 (fun u => Real.log (Ω (u,vB))) Iu u| ≤ E) →
      (∀ v ∈ Iv, |iteratedDerivWithin 3 (fun v => Real.log (Ω (0,v))) Iv v| ≤ E) →
      (∀ u ∈ Iu, |iteratedDerivWithin 4 (fun u => r (u,vB)) Iu u| ≤ E) →
      (∀ v ∈ Iv, |iteratedDerivWithin 4 (fun v => r (0,v)) Iv v| ≤ E) →
      holderSemi1 α Iu (iteratedDerivWithin 3 (fun u => φ (u,vB)) Iu) ≤ ENNReal.ofReal E →
      holderSemi1 α Iv (iteratedDerivWithin 3 (fun v => φ (0,v)) Iv) ≤ ENNReal.ofReal E →
      holderSemi1 (α-1/2) Iu (iteratedDerivWithin 3 (fun u => Real.log (Ω (u,vB))) Iu) ≤ ENNReal.ofReal E →
      holderSemi1 (α-1/2) Iv (iteratedDerivWithin 3 (fun v => Real.log (Ω (0,v))) Iv) ≤ ENNReal.ofReal E →
      holderSemi1 (α-1/2) Iu (iteratedDerivWithin 4 (fun u => r (u,vB)) Iu) ≤ ENNReal.ofReal E →
      holderSemi1 (α-1/2) Iv (iteratedDerivWithin 4 (fun v => r (0,v)) Iv) ≤ ENNReal.ofReal E →
      let S := rhoTDomain (c3RestartFar a τ eta l0)
      c3xWeightedDerivativeSize 3 α S (pullbackRhoT φ)+
        c3xHolderDerivativeSize 4 (α-1/2) S (pullbackRhoT r)+
        c3xHolderDerivativeSize 3 (α-1/2) S (pullbackRhoT (fun p => Real.log (Ω p))) ≤ ENNReal.ofReal (A*(1+E)) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let r0 := (eta/4)/K
  let ell := a+1
  have hr0 : 0 < r0 := by dsimp [r0]; positivity
  have hell : 1 ≤ ell := by dsimp [ell]; linarith
  obtain ⟨B,J,hB,hJ,hLow⟩ := c3Upg_far_low_jets_uniform K M a L α eta C hK hM ha hα hη hC
  obtain ⟨F,hF,hFar⟩ := c3Upg_far_holder_mixed_exponents_low_uniform r0 B J ell hr0 hB hJ hell
  let W := 1+Real.sqrt (2*a)+Real.sqrt a
  let A := (16*W+48)*F
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨A,by dsimp [A,W]; positivity,?_⟩
  intro Λ R τ l0 d D Ω r φ hL hητ hτa hstep haR hdev hd hNorm hD hb hTop hOld hp hr hw
  dsimp only
  let uB := τ-eta+eta/4
  let vB := τ-eta/2
  let vT := min a (τ-eta+2*l0)
  let Q := c3RestartFar a τ eta l0
  have hu : 0 < uB := by dsimp [uB]; linarith
  have hv : vB < vT := by dsimp [vB,vT]; apply lt_min <;> linarith
  have hul : uB-0 ≤ ell := by dsimp [uB,ell]; linarith
  have hvl : vT-vB ≤ ell := by dsimp [vT,vB,ell]; linarith [min_le_left a (τ-eta+2*l0)]
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv)
  have hQD : Q ⊆ lowerRegion a D := by
    intro p hp
    exact ⟨hp.1.1,by linarith [c3RestartFar_separation hp],hp.2.2.trans (min_le_left _ _),
      c3RestartFar_subset_development hD hη.le hp⟩
  have hs := (Cxt273.c3Upg_farRectangle hdev hd hα hD haR hτa hη hητ hstep hOld hp hr hw).1
  have hd2 := YClass.gtCtY1_c3_mem hd.1 α hα.2
  obtain ⟨hΛ,bΩ,br,bp,bw⟩ := hLow Λ R τ l0 d D Ω r φ hL hητ hτa hstep haR hdev hd2 hNorm hD hb hTop
  have hradius : ∀ p ∈ Q, r0 ≤ r p := by
    intro p hp
    exact (div_le_div_of_nonneg_right (c3RestartFar_separation hp) hK0.le).trans
      (ctxPersStep0_radius_lower hdev hb (hQD hp))
  have cp := hs.2.2.2.2.1
  have cr : ContDiffOn ℝ 4 r Q := by simpa [Q] using hs.2.2.2.1
  have cw : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) Q := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  intro E hE pU pV wU wV rU rV hpU hpV hwU hwV hrU hrV
  have sups (n : ℕ) (f : ℝ × ℝ → ℝ) (cf : ContDiffOn ℝ n f Q)
      (hU : ∀ u ∈ Icc 0 uB, |iteratedDerivWithin n (fun u => f (u,vB)) (Icc 0 uB) u| ≤ E)
      (hV : ∀ v ∈ Icc vB vT, |iteratedDerivWithin n (fun v => f (0,v)) (Icc vB vT) v| ≤ E) :
      (∀ u ∈ Icc 0 uB, |((pd Q true)^[n] f) (u,vB)| ≤ E) ∧
      (∀ v ∈ Icc vB vT, |((pd Q false)^[n] f) (0,v)| ≤ E) := by
    have eu := GGGou2.iterate_partialU_edge (uniqueDiffOn_Icc hu) hQ (show vB ∈ Icc vB vT from ⟨le_rfl,hv.le⟩) n cf
    have ev := GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hv) hQ (show (0:ℝ) ∈ Icc 0 uB from ⟨le_rfl,hu.le⟩) n cf
    constructor
    · intro u hu'
      change |((partialU Q)^[n] f) (u,vB)| ≤ E
      have ee : ((partialU Q)^[n] f) (u,vB) = _ := eu u hu'
      rw [ee]; exact hU u hu'
    · intro v hv'
      change |((partialV Q)^[n] f) (0,v)| ≤ E
      have ee : ((partialV Q)^[n] f) (0,v) = _ := ev v hv'
      rw [ee]; exact hV v hv'
  have sp := sups 3 φ cp pU pV
  have sw := sups 3 (fun p => Real.log (Ω p)) cw wU wV
  have sr := sups 4 r cr rU rV
  have ep := ctxHol_edge_holder_pairs hu hv 3 cp ENNReal.ofReal_ne_top hpU hpV
  have ew := ctxHol_edge_holder_pairs hu hv 3 cw ENNReal.ofReal_ne_top hwU hwV
  have er := ctxHol_edge_holder_pairs hu hv 4 cr ENNReal.ofReal_ne_top hrU hrV
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,ite_true,Bool.false_eq_true,ite_false,ENNReal.toReal_ofReal hE] at sp sw sr ep ew er
  obtain ⟨pf,wf,rf⟩ := hFar Λ 0 uB vB vT α (α-1/2) hΛ hu hv hul hvl
    (by linarith only [hα.1]) (by linarith) hα.2.le Ω r φ hs bΩ br bp bw hradius E hE
    sp.1 sp.2 sw.1 sw.2 sr.1 sr.2 ep.1 ep.2 ew.1 ew.2 er.1 er.2
  have hNum : 0 ≤ F*(1+E) := by positivity
  have pH := c3Hol_null_to_rhoT hQ 3 cp hNum (by linarith only [hα.1]) hα.2.le pf
  have wH := c3Hol_null_to_rhoT hQ 3 cw hNum (by linarith only [hα.1]) (by linarith only [hα.2]) wf
  have rH := c3Hol_null_to_rhoT hQ 4 cr hNum (by linarith only [hα.1]) (by linarith only [hα.2]) rf
  have coords (x : ℝ × ℝ) (hx : x ∈ rhoTDomain Q) : 0 ≤ x.1 ∧ x.1 ≤ a ∧ 0 ≤ x.2 ∧ x.2 ≤ a := by
    have hh := hQD hx
    dsimp [rhoTInv] at hh
    exact ⟨by linarith [hh.2.1],by linarith [hh.1,hh.2.2.1],by linarith [hh.1,hh.2.1],by linarith [hh.2.1,hh.2.2.1]⟩
  have diam (x : ℝ × ℝ) (hx : x ∈ rhoTDomain Q) (y : ℝ × ℝ) (hy : y ∈ rhoTDomain Q) : zDist x y ≤ 2*a := by
    have hxx := coords x hx
    have hyy := coords y hy
    apply (CextO.zDist_le_twice_dist x y).trans
    apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have pZ := (weightedSize_le_holderSize diam (fun x hx => (coords x hx).2.1)).trans
    (mul_le_mul_of_nonneg_left pH (by positivity))
  calc _ ≤ ENNReal.ofReal W*ENNReal.ofReal (2^(3+1)*(F*(1+E)))+
      ENNReal.ofReal (2^(4+1)*(F*(1+E)))+ENNReal.ofReal (2^(3+1)*(F*(1+E))) := add_le_add (add_le_add pZ rH) wH
    _ = ENNReal.ofReal (A*(1+E)) := by
      rw [← ENNReal.ofReal_mul hW,← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [A]
      norm_num
      ring

end CriticalCollapse.Upg277
