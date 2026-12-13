module

public import CriticalCollapse.Proofs.GtChain176.GeometryTransport
public import CriticalCollapse.Proofs.GtChain176.Coupled

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b ZClass

/-- Graph node C3-HOL: sequential Hölder transport
of the pure third log lapse jets and pure fourth radius jets. The lower
forcing and remainder bounds are the proved coefficient-algebra inputs;
the dependence on the scalar and edge Hölder sizes is explicitly affine. -/
theorem c3Hol_geometry_pure_holder {Λ u₀ u₁ v₀ v₁ B K Z E γ ell : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hZ : 0 ≤ Z) (hE : 0 ≤ E) (hKB : K ≤ B)
    (hell : 1 ≤ ell) (huLen : u₁-u₀ ≤ ell) (hvLen : v₁-v₀ ≤ ell) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hs : IsDoubleNullSolution 3 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω r φ)
    (hr : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, 0 < r p)
    (br : JetDist 4 (Icc u₀ u₁ ×ˢ Icc v₀ v₁) r (fun _ => 0) K)
    (bp : JetDist 3 (Icc u₀ u₁ ×ˢ Icc v₀ v₁) φ (fun _ => 0) K)
    (bw : JetDist 3 (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (fun q => Real.log (Ω q)) (fun _ => 0) K)
    (bF : JetDist 3 (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (radiusForcing Λ Ω r) (fun _ => 0) B)
    (bR : ∀ d : Bool,
      JetDist 1 (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (omegaRemainder3 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) d Ω r φ) (fun _ => 0) B ∧
      JetDist 1 (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (radiusRemainder3 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) d Ω r) (fun _ => 0) B)
    (hz : ∀ d : Bool, holderSemi γ (Icc u₀ u₁ ×ˢ Icc v₀ v₁)
      (pd (Icc u₀ u₁ ×ˢ Icc v₀ v₁) d (pd (Icc u₀ u₁ ×ˢ Icc v₀ v₁) d (pd (Icc u₀ u₁ ×ˢ Icc v₀ v₁) d φ))) ≤ ENNReal.ofReal Z)
    (heW : let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁; let ω := fun q => Real.log (Ω q)
      (∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
        |pd Q true (pd Q true (pd Q true ω)) (u,v₀)-pd Q true (pd Q true (pd Q true ω)) (u',v₀)| ≤ E*|u-u'|^γ) ∧
      (∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
        |pd Q false (pd Q false (pd Q false ω)) (u₀,v)-pd Q false (pd Q false (pd Q false ω)) (u₀,v')| ≤ E*|v-v'|^γ))
    (heR : let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
      (∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
        |pd Q true (pd Q true (pd Q true (pd Q true r))) (u,v₀)-pd Q true (pd Q true (pd Q true (pd Q true r))) (u',v₀)| ≤ E*|u-u'|^γ) ∧
      (∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
        |pd Q false (pd Q false (pd Q false (pd Q false r))) (u₀,v)-pd Q false (pd Q false (pd Q false (pd Q false r))) (u₀,v')| ≤ E*|v-v'|^γ)) :
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    let ω := fun q => Real.log (Ω q)
    let W := E+ell*(B*Z+(K*B+B)*ell)+(B*K+B)*ell
    (∀ d : Bool, holderSemi γ Q (pd Q d (pd Q d (pd Q d ω))) ≤ ENNReal.ofReal W) ∧
    (∀ d : Bool, holderSemi γ Q (pd Q d (pd Q d (pd Q d (pd Q d r)))) ≤
      ENNReal.ofReal (E+ell*(B*W+(K*B+B)*ell)+(B*K+B)*ell)) := by
  dsimp only at heW heR ⊢
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let ω := fun q => Real.log (Ω q)
  let W := E+ell*(B*Z+(K*B+B)*ell)+(B*K+B)*ell
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have cr : ContDiffOn ℝ 4 r Q := by simpa [Q] using hs.2.2.2.1
  have cp := hs.2.2.2.2.1
  have cw : ContDiffOn ℝ 3 ω Q := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have creg := c3Hol_geometry_regular (Λ := Λ) hs.2.1 hs.2.2.1 cr cp hs.2.2.2.2.2.1 hr
  have ht := c3Hol_geometry_top_transport hu hv hs hr
  have cpure {f : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ 3 f Q) (d : Bool) :
      ContinuousOn (pd Q d (pd Q d (pd Q d f))) Q :=
    (pd_contDiffOn hs.2.1 (pd_contDiffOn hs.2.1 (pd_contDiffOn hs.2.1 cf d) d) d).continuousOn
  have bpure {f : ℝ × ℝ → ℝ} (bf : JetDist 3 Q f (fun _ => 0) K) (d : Bool) :
      ∀ p ∈ Q, |pd Q d (pd Q d (pd Q d f)) p| ≤ K := by
    intro p hp; simpa only [sub_zero] using (((bf.pd_zero d).pd_zero d).pd_zero d).zero p hp
  have cG (d : Bool) : ContDiffOn ℝ 1 (fun p => -(pd Q (!d) φ p)) Q :=
    ((pd_contDiffOn hs.2.1 cp (!d)).of_le (by norm_num)).neg
  have bG (d : Bool) : JetDist 1 Q (fun p => -(pd Q (!d) φ p)) (fun _ => 0) B := by
    have h : JetDist 1 Q (fun p => -(pd Q (!d) φ p)) (fun _ => 0) K := by
      simpa only [neg_zero] using jetDist_neg hs.2.1
        ((pd_contDiffOn hs.2.1 cp (!d)).of_le (by norm_num)) contDiffOn_const (bp.pd_zero (!d)).lower
    exact h.mono hKB
  have hw : ∀ d : Bool, holderSemi γ Q (pd Q d (pd Q d (pd Q d ω))) ≤ ENNReal.ofReal W := by
    intro d; cases d
    · exact c3Hol_coupled_holder_v hB hK hZ hE hell hu.le huLen hvLen hγ0 hγ1
        (cpure cw false) (cpure cp false) (cG false) (creg.2.2 false).2.1
        (bG false) (bR false).1 (bpure bw false) (bpure bp false) (hz false) heW.2 ht.2.1
    · exact c3Hol_coupled_holder_u hB hK hZ hE hell hv.le huLen hvLen hγ0 hγ1
        (cpure cw true) (cpure cp true) (cG true) (creg.2.2 true).2.1
        (bG true) (bR true).1 (bpure bw true) (bpure bp true) (hz true) heW.1 ht.1
  refine ⟨hw,?_⟩
  have crpure (d : Bool) : ContinuousOn (pd Q d (pd Q d (pd Q d (pd Q d r)))) Q :=
    (pd_contDiffOn hs.2.1 (pd_contDiffOn hs.2.1 (pd_contDiffOn hs.2.1 (pd_contDiffOn hs.2.1 cr d) d) d) d).continuousOn
  have brpure (d : Bool) : ∀ p ∈ Q, |pd Q d (pd Q d (pd Q d (pd Q d r))) p| ≤ K := by
    intro p hp; simpa only [sub_zero] using ((((br.pd_zero d).pd_zero d).pd_zero d).pd_zero d).zero p hp
  intro d; cases d
  · exact c3Hol_coupled_holder_v hB hK hW hE hell hu.le huLen hvLen hγ0 hγ1
      (crpure false) (cpure cw false) (creg.2.1.of_le (by norm_num)) (creg.2.2 false).2.2.2
      bF.lower.lower (bR false).2 (brpure false) (bpure bw false) (hw false) heR.2 ht.2.2.2
  · exact c3Hol_coupled_holder_u hB hK hW hE hell hv.le huLen hvLen hγ0 hγ1
      (crpure true) (cpure cw true) (creg.2.1.of_le (by norm_num)) (creg.2.2 true).2.2.2
      bF.lower.lower (bR true).2 (brpure true) (bpure bw true) (hw true) heR.1 ht.2.2.1

end CriticalCollapse.GtChain176
