module

public import CriticalCollapse.Proofs.Upg277.BoundedFarTracked
public import CriticalCollapse.Proofs.Upg277.BottomUniformBound
public import CriticalCollapse.Proofs.Upg277.ConeUniformBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b CextO2 YClass ZClass BdBondi Cxt273 CextO3
open scoped ENNReal

/-- Graph node C3-UPG(iv), quantitative far piece (615,619–622): all twelve physical edge inputs are produced
from the actual original datum, old T2 and three old tracked bounds.
The far tracked sum is affine in those four high quantities, with every
coefficient fixed before the fields and restart time. -/
theorem c3Upg_far_affine_boundedScale (K M s L α eta C : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (hs : 0 < s) (hL0 : 0 ≤ L) (hα : 1/2 < α ∧ α < 1)
    (hη : 0 < eta) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧
    ∀ (a : ℝ), 0 < a → a ≤ s →
    ∀ (Λ R τ l0 : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      |Λ|=L → eta ≤ τ → τ<a → eta=l0/4 → a ≤ 2*R →
      IsDevelopment 2 Λ R d D Ω r φ → MemY3 α R d → yNorm α R d ≤ M →
      centreTriangle 0 a ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C →
      ContDiffOn ℝ 3 Ω (centreTriangle 0 τ) ∧ ContDiffOn ℝ 4 r (centreTriangle 0 τ) ∧ ContDiffOn ℝ 3 φ (centreTriangle 0 τ) →
      ∀ P W T : ℝ, 0 ≤ P → 0 ≤ W → 0 ≤ T →
      c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) ≤ ENNReal.ofReal P →
      c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT (fun p => Real.log (Ω p))) ≤ ENNReal.ofReal W →
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) ≤ ENNReal.ofReal T →
      let ell := s+1
      let q := (eta/8)^(-(1/2:ℝ))+(eta/16)^(-(1/2:ℝ))
      let H := ((eta/4)^(-(1/2:ℝ))+4*(eta/4)^(-α))/8
      let P0 := y3Norm α R d
      let E := (24*C/eta+8*q*ell*P)+(24*C/eta+8*ell*W)+(24*C/eta+16*ell*T)+
        8*q*P+8*W+16*T+P0/8+(4*M^2+2*ell*M^2+2*ell*M*P0)+H*P0+
        (6*ell*M^2+(6*ell*M+6*ell^2*M+2*ell^2*M*H)*P0)
      let S := rhoTDomain (c3RestartFar a τ eta l0)
      c3xWeightedDerivativeSize 3 α S (pullbackRhoT φ)+
        c3xHolderDerivativeSize 4 (α-1/2) S (pullbackRhoT r)+
        c3xHolderDerivativeSize 3 (α-1/2) S (pullbackRhoT (fun p => Real.log (Ω p))) ≤ ENNReal.ofReal (A*(1+E)) := by
  obtain ⟨A,hA,hFar⟩ := c3Upg_far_tracked_boundedScale K M s L α eta C hK hM hs hL0 hα hη hC
  refine ⟨A,hA,?_⟩
  intro a ha has Λ R τ l0 d D Ω r φ hL hητ hτa hstep haR hdev hd hNorm hD hb hTop hreg P W T hP hW hT hp hw hr
  dsimp only
  let ell := s+1
  let q := (eta/8)^(-(1/2:ℝ))+(eta/16)^(-(1/2:ℝ))
  let H := ((eta/4)^(-(1/2:ℝ))+4*(eta/4)^(-α))/8
  let P0 := y3Norm α R d
  let b1 := 24*C/eta+8*q*ell*P
  let b2 := 24*C/eta+8*ell*W
  let b3 := 24*C/eta+16*ell*T
  let b4 := 8*q*P
  let b5 := 8*W
  let b6 := 16*T
  let b7 := P0/8
  let b8 := 4*M^2+2*ell*M^2+2*ell*M*P0
  let b9 := H*P0
  let b10 := 6*ell*M^2+(6*ell*M+6*ell^2*M+2*ell^2*M*H)*P0
  let E := b1+b2+b3+b4+b5+b6+b7+b8+b9+b10
  have hell : 1 ≤ ell := by dsimp [ell]; linarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hP0 : 0 ≤ P0 := y3Norm_nonneg
  have hb1 : 0 ≤ b1 := by dsimp [b1]; positivity
  have hb2 : 0 ≤ b2 := by dsimp [b2]; positivity
  have hb3 : 0 ≤ b3 := by dsimp [b3]; positivity
  have hb4 : 0 ≤ b4 := by dsimp [b4]; positivity
  have hb5 : 0 ≤ b5 := by dsimp [b5]; positivity
  have hb6 : 0 ≤ b6 := by dsimp [b6]; positivity
  have hb7 : 0 ≤ b7 := by dsimp [b7]; positivity
  have hb8 : 0 ≤ b8 := by dsimp [b8]; positivity
  have hb9 : 0 ≤ b9 := by dsimp [b9]; positivity
  have hb10 : 0 ≤ b10 := by dsimp [b10]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have e1 : b1 ≤ E := by dsimp [E]; linarith
  have e2 : b2 ≤ E := by dsimp [E]; linarith
  have e3 : b3 ≤ E := by dsimp [E]; linarith
  have e4 : b4 ≤ E := by dsimp [E]; linarith
  have e5 : b5 ≤ E := by dsimp [E]; linarith
  have e6 : b6 ≤ E := by dsimp [E]; linarith
  have e7 : b7 ≤ E := by dsimp [E]; linarith
  have e8 : b8 ≤ E := by dsimp [E]; linarith
  have e9 : b9 ≤ E := by dsimp [E]; linarith
  have e10 : b10 ≤ E := by dsimp [E]; linarith
  have hpfin := hp.trans_lt ENNReal.ofReal_lt_top
  have hwfin := hw.trans_lt ENNReal.ofReal_lt_top
  have hrfin := hr.trans_lt ENNReal.ofReal_lt_top
  have hDτ : centreTriangle 0 τ ⊆ D := fun p hp => hD ⟨hp.1,hp.2.1,hp.2.2.trans hτa.le⟩
  obtain ⟨ps,ws,rs⟩ := c3Upg_far_bottom_sup_uniform hdev hα hη hητ hτa hD hC hP hW hT hreg hTop hp hw hr
  obtain ⟨ph,wh,rh⟩ := c3Upg_far_bottom_holder_le hdev hα hη hητ hDτ hreg hpfin hrfin hwfin
  let v0 := τ-eta/2
  let v1 := min a (τ-eta+2*l0)
  have hv0 : eta/2 ≤ v0 := by dsimp [v0]; linarith
  have hv : v0 < v1 := by dsimp [v0,v1]; apply lt_min <;> linarith
  have hvR : v1 ≤ 2*R := (min_le_left _ _).trans haR
  have hv1 : v1 ≤ ell := (min_le_left _ _).trans (by dsimp [ell]; linarith)
  obtain ⟨pc,wc,phc,whc,rz⟩ := c3Upg_cone_edges_uniform hdev hd hα hη hv0 hv hvR hM hNorm hell hv1
  have phb : _ ≤ ENNReal.ofReal b4 := ph.trans (by
    calc _ ≤ ENNReal.ofReal (8*q)*ENNReal.ofReal P := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 8*q)])
  have whb : _ ≤ ENNReal.ofReal b5 := wh.trans (by
    calc _ ≤ 8*ENNReal.ofReal W := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by rw [show (8:ENNReal)=ENNReal.ofReal (8:ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)])
  have rhb : _ ≤ ENNReal.ofReal b6 := rh.trans (by
    calc _ ≤ 16*ENNReal.ofReal T := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by rw [show (16:ENNReal)=ENNReal.ofReal (16:ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16)])
  have rSup : ∀ v ∈ Icc v0 v1, |iteratedDerivWithin 4 (fun v => r (0,v)) (Icc v0 v1) v| ≤ E := by
    intro v hv'
    rw [rz v hv',abs_zero]
    exact hE
  have rHol : holderSemi1 (α-1/2) (Icc v0 v1) (iteratedDerivWithin 4 (fun v => r (0,v)) (Icc v0 v1)) ≤ ENNReal.ofReal E := by
    apply holderSemi1_le_of_pair_bound
    intro x hx y hy _
    rw [rz x hx,rz y hy]
    simpa using mul_nonneg hE (Real.rpow_nonneg (abs_nonneg (x-y)) (α-1/2))
  exact hFar a ha has Λ R τ l0 d D Ω r φ hL hητ hτa hstep haR hdev hd hNorm hD hb hTop hreg hpfin hrfin hwfin E hE
    (fun u hu => (ps u hu).trans (le_trans (by dsimp [b1,ell,q]; gcongr) e1)) (fun v hv => (pc v hv).trans e7)
    (fun u hu => (ws u hu).trans (le_trans (by dsimp [b2,ell]; gcongr) e2)) (fun v hv => (wc v hv).trans e8)
    (fun u hu => (rs u hu).trans (le_trans (by dsimp [b3,ell]; gcongr) e3)) rSup
    (phb.trans (ENNReal.ofReal_le_ofReal e4)) (phc.trans (ENNReal.ofReal_le_ofReal e9))
    (whb.trans (ENNReal.ofReal_le_ofReal e5)) (whc.trans (ENNReal.ofReal_le_ofReal e10))
    (rhb.trans (ENNReal.ofReal_le_ofReal e6)) rHol

end CriticalCollapse.Upg277
