module

public import CriticalCollapse.Proofs.Upg277.TraceNormBound
public import CriticalCollapse.Proofs.Upg277.QuantitativeTrace
public import CriticalCollapse.Proofs.Cxt273.RestartTraces

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4 Loc4b YClass ZClass Cxt273
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), actual old cone norm (619–622; C3-INVp L.400–410): the scheduled old trace has
an explicit Y3 norm affine in its low C2 cap and the old tracked scalar
size. The old third-order compact norm is used only to establish class
membership, and does not enter the numerical estimate. -/
theorem c3Upg_oldTrace_y3Norm_bound {α τ eta B P : ℝ} {φ : ℝ × ℝ → ℝ}
    (hα : 1/2 < α ∧ α < 1) (hη : 0 < eta) (hητ : eta ≤ τ)
    (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hφ : ContDiffOn ℝ 3 φ (centreTriangle 0 τ))
    (hp : c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) ≤ ENNReal.ofReal P)
    (hLow : ckNorm 2 eta (fun x => φ (τ-eta,τ-eta+x)) ≤ B) :
    MemY3 α eta (fun x => φ (τ-eta,τ-eta+x)) ∧
      y3Norm α eta (fun x => φ (τ-eta,τ-eta+x)) ≤
        B+2*B/eta+8*P*eta^(α-1/2)+(181/100)*P := by
  let u := τ-eta
  let A := rhoTDomain (centreTriangle 0 τ)
  let f := pullbackRhoT φ
  have hτ : 0 < τ := hη.trans_le hητ
  have hA : UniqueDiffOn ℝ A := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hτ)
  have hcpt : IsCompact A := GC3.rhoTDomain_compact (LocPos.isCompact_centreTriangle 0 τ)
  have hf := contDiffOn_pullbackRhoT hφ
  have he : A = triangle 0 τ := by
    simpa only [zero_add,Mt2Fix201.triangle_eq_deltaJ] using C3Gauge.loc4Gauge_deltaJ 0 τ
  have hs := Znorm186.fieldSemis_le_zTop hA hf hP (by rwa [← Znorm186.weightedSize_eq_zTop])
  have hX : MemX3Alpha α 0 τ f := by
    unfold MemX3Alpha
    dsimp only
    rw [← he]
    exact ⟨hα.1,hα.2,hτ,hf,Loc4Tame157.bddAbove_fieldCkSet hcpt hA hf,hs.1,hs.2.1⟩
  have hu : u ∈ Ico 0 (0+τ) := ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
  have hmem := (c3Invp_trace hX u hu).1
  have htrace : outgoingTraceData f u = (fun x => φ (u,u+x)) := by
    funext x
    change φ (rhoTInv (outgoingTracePoint u (u+x))) = φ (u,u+x)
    congr 1
    ext <;> dsimp [rhoTInv,outgoingTracePoint] <;> ring
  have hlen : 0+τ-u=eta := by dsimp [u]; ring
  rw [htrace,hlen] at hmem
  have hWeighted : y3Semi α eta (fun x => φ (u,u+x)) ≤ (181/100)*P := by
    have hh := (trace_bounds hα.1 hτ hX.2.2.2.1 hX.2.2.2.2.1 hX.2.2.2.2.2.1 hX.2.2.2.2.2.2 hu.1 hu.2).2.2
    rw [htrace,hlen] at hh
    have hb : fieldCombinedSemi 3 (α-1/2) α (triangle 0 τ) f ≤ P := by simpa only [he] using hs.2.2
    exact hh.trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  let γ : ℝ → ℝ × ℝ := fun x => (x/2,u+x/2)
  have hγ : ∀ x, HasDerivAt γ (1/2,1/2) x := by
    intro x
    convert ((hasDerivAt_id x).div_const 2).prodMk
      ((hasDerivAt_const x u).add ((hasDerivAt_id x).div_const 2)) using 1 <;> norm_num [γ]
  have hγeq (x : ℝ) : rhoTInv (γ x) = (u,u+x) := by
    dsimp [rhoTInv,γ]
    ext <;> dsimp <;> ring
  have hmap : MapsTo γ (Icc 0 eta) A := by
    intro x hx
    change rhoTInv (γ x) ∈ centreTriangle 0 τ
    rw [hγeq]
    exact ⟨by dsimp [u]; linarith,by linarith [hx.1],by dsimp [u]; linarith [hx.2]⟩
  have hlip : ∀ x ∈ Icc 0 eta, ∀ y ∈ Icc 0 eta, zDist (γ x) (γ y) ≤ |x-y| := by
    intro x _ y _
    dsimp [zDist,γ]
    apply Real.sqrt_le_iff.mpr
    exact ⟨abs_nonneg _,by nlinarith [sq_abs (x-y)]⟩
  have hholder : c3xHolderDerivativeSize 3 (α-1/2) A f ≤ ENNReal.ofReal P := by
    apply le_trans ?_ hp
    unfold c3xHolderDerivativeSize c3xWeightedDerivativeSize
    exact iSup_mono fun _ => le_self_add
  have hh := affine_trace_holder_le hη hA hf hγ hmap (by norm_num) (by norm_num)
    (by linarith only [hα.1] : 0 ≤ α-1/2) hlip (hholder.trans_lt ENNReal.ofReal_lt_top)
  have hfun : f ∘ γ = (fun x => φ (u,u+x)) := by
    funext x
    change φ (rhoTInv (γ x)) = φ (u,u+x)
    rw [hγeq]
  rw [hfun] at hh
  have hh' : _ ≤ ENNReal.ofReal (8*P) := hh.trans (by
    calc _ ≤ ENNReal.ofReal (2^3:ℝ)*ENNReal.ofReal P := mul_le_mul_of_nonneg_left hholder (by positivity)
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2^3)]; norm_num)
  exact ⟨hmem,c3Upg_y3Norm_of_low_and_top hη hα.1.le hB (by positivity) hmem hLow hh' hWeighted⟩

end CriticalCollapse.Upg277
