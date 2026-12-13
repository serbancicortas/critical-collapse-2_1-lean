module

public import CriticalCollapse.Proofs.GtChain176.ScalarHolder
public import CriticalCollapse.Proofs.GtChain176.GeometryHolder
public import CriticalCollapse.Proofs.GtChain176.GeometryBounds
public import CriticalCollapse.Proofs.GtChain176.Mixed
public import CriticalCollapse.Proofs.GtChain176.Edges
public import CriticalCollapse.Proofs.GtChain176.Numbers

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b ZClass

/-- Graph node C3-HOL, quantitative clauses: one
constant chosen from the radius gap, rectangle lengths and C³ sup control
works for all solutions and all edge Hölder sizes, independently of the
Hölder exponents in [0,1]. These are the source's C³-sup-norm form of the
constant scope; the full node below derives this sup control by compactness. -/
theorem c3Hol_holder_uniform (r₀ K ell : ℝ) (hr₀ : 0 < r₀) (hK1 : 1 ≤ K) (hell : 1 ≤ ell) :
    ∃ C > 0, ∀ (Λ u₀ u₁ v₀ v₁ α β Ep Eg : ℝ),
      u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
      0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 → 0 ≤ Ep → 0 ≤ Eg → |Λ| ≤ K →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
      IsDoubleNullSolution 3 Λ Q Ω r φ →
      JetDist 4 Q r (fun _ => 0) K → JetDist 3 Q φ (fun _ => 0) K →
      JetDist 3 Q (fun q => Real.log (Ω q)) (fun _ => 0) K →
      (∀ p ∈ Q, r₀ ≤ r p) → (∀ p ∈ Q, Ω p ≤ K) →
      edgeHolder 3 α u₀ u₁ v₀ v₁ φ ≤ ENNReal.ofReal Ep →
      edgeHolder 3 β u₀ u₁ v₀ v₁ (fun q => Real.log (Ω q))+
        edgeHolder 4 β u₀ u₁ v₀ v₁ r ≤ ENNReal.ofReal Eg →
      (∀ w : List Bool, w.length=3 → holderSemi α Q (wordPartial Q w φ) ≤ ENNReal.ofReal (C*(1+Ep))) ∧
      (∀ w : List Bool, w.length=3 → holderSemi (min α β) Q (wordPartial Q w (fun q => Real.log (Ω q))) ≤ ENNReal.ofReal (C*(1+Ep+Eg))) ∧
      (∀ w : List Bool, w.length=4 → holderSemi (min α β) Q (wordPartial Q w r) ≤ ENNReal.ofReal (C*(1+Ep+Eg))) := by
  have hK : 0 ≤ K := by linarith
  have hell0 : 0 ≤ ell := by linarith
  obtain ⟨F,hF,hforce⟩ := gt22_forcingJets_uniform 2 0 r₀ K hr₀ hK
  obtain ⟨J,hJ,hexp⟩ := gt22_expJets_uniform 3 K K hK hK
  obtain ⟨B,hB,hgeo⟩ := c3Hol_geometry_uniform K J F hK hJ hF
  let M := B+K
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hBM : B ≤ M := by dsimp [M]; linarith
  have hKM : K ≤ M := by dsimp [M]; linarith
  obtain ⟨P,hP,hscalar⟩ := c3Hol_scalar_pure_holder r₀ K ell hr₀ hK hell
  obtain ⟨CW,hCW,CR,hCR,hchain⟩ := c3Hol_chain_constants M K P ell hM hK hP.le hell0
  let C := 1+P+CW+CR+(F+F+M+M)*ell
  have hC : 0 < C := by dsimp [C]; positivity
  have hPC : P ≤ C := by dsimp [C]; nlinarith
  have hWC : CW ≤ C := by dsimp [C]; nlinarith
  have hRC : CR ≤ C := by dsimp [C]; nlinarith
  have hFC : F*ell+F*ell ≤ C := by dsimp [C]; nlinarith
  have hMC : M*ell+M*ell ≤ C := by dsimp [C]; nlinarith
  refine ⟨C,hC,?_⟩
  intro Λ u₀ u₁ v₀ v₁ α β Ep Eg hu hv huLen hvLen hα0 hα1 hβ0 hβ1 hEp hEg hΛ Ω r φ Q hs br bp bw hr hΩb eP eG
  have cr : ContDiffOn ℝ 4 r Q := by simpa [Q] using hs.2.2.2.1
  have cp := hs.2.2.2.2.1
  have cΩ := hs.2.2.1
  have hΩ := hs.2.2.2.2.2.1
  have cw : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) Q := cΩ.log (fun p hp => (hΩ p hp).ne')
  have hrad : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hr p hp)
  have bF : JetDist 2 Q (phiForcing Q r φ) (fun _ => 0) F := by
    have hh := hforce Q hs.2.1 r (fun _ => 0) φ (cr.of_le (by norm_num)) contDiffOn_const cp
      br.lower (JetDist.refl hK) bp hr (fun _ _ => by simpa only [Real.exp_zero] using hK1)
    exact hh.1
  have bΩ : JetDist 3 Q Ω (fun _ => 0) J := by
    have hh := hexp Q hs.2.1 (fun q => Real.log (Ω q)) cw bw
      (fun p hp => by rw [Real.exp_log (hΩ p hp)]; exact hΩb p hp)
    exact hh.congr (fun p hp => Real.exp_log (hΩ p hp)) (fun _ _ => rfl)
  have hg := hgeo Λ Q hΛ hs.2.1 Ω r φ cΩ cr cp hΩ hrad bΩ br bp bw bF
  have bW := hg.1.mono hBM
  have bR := hg.2.1.mono hBM
  have bRem (d : Bool) : JetDist 1 Q (omegaRemainder3 Λ Q d Ω r φ) (fun _ => 0) M ∧
      JetDist 1 Q (radiusRemainder3 Λ Q d Ω r) (fun _ => 0) M := ⟨(hg.2.2 d).1.mono hBM,(hg.2.2 d).2.mono hBM⟩
  have eφ := c3Hol_edge_pairs hu hv 3 cp hEp eP
  have eω := c3Hol_edge_pairs hu hv 3 cw hEg ((le_add_of_nonneg_right (zero_le)).trans eG)
  have er := c3Hol_edge_pairs hu hv 4 cr hEg ((le_add_of_nonneg_left (zero_le)).trans eG)
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at eφ eω er
  let γ := min α β
  have hγ0 : 0 ≤ γ := le_min hα0 hβ0
  have hγ1 : γ ≤ 1 := (min_le_left α β).trans hα1
  have eφUγ := c3Hol_edge_lower hell huLen hEp hγ0 (min_le_left α β) hα1 eφ.1
  have eφVγ := c3Hol_edge_lower hell hvLen hEp hγ0 (min_le_left α β) hα1 eφ.2
  have eωUγ := c3Hol_edge_lower hell huLen hEg hγ0 (min_le_right α β) hβ1 eω.1
  have eωVγ := c3Hol_edge_lower hell hvLen hEg hγ0 (min_le_right α β) hβ1 eω.2
  have erUγ := c3Hol_edge_lower hell huLen hEg hγ0 (min_le_right α β) hβ1 er.1
  have erVγ := c3Hol_edge_lower hell hvLen hEg hγ0 (min_le_right α β) hβ1 er.2
  have hpure := hscalar Λ u₀ u₁ v₀ v₁ α Ep hu hv huLen hvLen hα0 hα1 hEp Ω r φ hs br bp hr eφ.1 eφ.2
  have hpureγ := hscalar Λ u₀ u₁ v₀ v₁ γ (ell*Ep) hu hv huLen hvLen hγ0 hγ1
    (by positivity) Ω r φ hs br bp hr eφUγ eφVγ
  have hgHolder := c3Hol_geometry_pure_holder hu hv hM hK (by positivity : 0 ≤ P*(1+ell*Ep))
    (by positivity : 0 ≤ ell*Eg) hKM hell huLen hvLen hγ0 hγ1 hs hrad br bp bw bR bRem hpureγ
    ⟨eωUγ,eωVγ⟩ ⟨erUγ,erVγ⟩
  have hn := hchain Ep Eg hEp hEg
  have hT : 1 ≤ 1+Ep+Eg := by linarith
  have hT0 : 0 ≤ 1+Ep+Eg := by linarith
  have hs2 : IsDoubleNullSolution 2 Λ Q Ω r φ :=
    ⟨by norm_num,hs.2.1,cΩ.of_le (by norm_num),cr.of_le (by norm_num),cp.of_le (by norm_num),hs.2.2.2.2.2⟩
  have heq := ctxHol_mixed_equations hs2 hrad
  have creg := c3Hol_geometry_regular (Λ := Λ) hs.2.1 cΩ cr cp hΩ hrad
  have cF := (c3Hol_scalarRemainders_regular hs.2.1 cr cp hrad).1
  have hint := ctxHol_rectangle_closure_interior hu hv
  refine ⟨?_,?_,?_⟩
  · apply c3Hol_all_words_holder hs.2.1 hint (by simpa [Q] using cp)
    · simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,ite_true] using
        (hpure true).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hPC (by positivity)))
    · simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,Bool.false_eq_true,ite_false] using
        (hpure false).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hPC (by positivity)))
    · intro w hw hwu hwv
      have hh := c3Hol_mixed_holder hF hell huLen hvLen hα0 hα1 hs.2.1 hint
        (by simpa [Q] using cp) (by simpa [Q] using cF) heq.1 bF w hw hwu hwv
      exact hh.trans (ENNReal.ofReal_le_ofReal (hFC.trans (le_mul_of_one_le_right hC.le (by linarith))))
  · apply c3Hol_all_words_holder hs.2.1 hint (by simpa [Q] using cw)
    · have hh := (hgHolder.1 true).trans (ENNReal.ofReal_le_ofReal (hn.1.trans (mul_le_mul_of_nonneg_right hWC hT0)))
      simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,ite_true] using hh
    · have hh := (hgHolder.1 false).trans (ENNReal.ofReal_le_ofReal (hn.1.trans (mul_le_mul_of_nonneg_right hWC hT0)))
      simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,Bool.false_eq_true,ite_false] using hh
    · intro w hw hwu hwv
      have hh := c3Hol_mixed_holder hM hell huLen hvLen hγ0 hγ1 hs.2.1 hint
        (by simpa [Q] using cw) (by simpa [Q] using creg.1) heq.2.1 bW w hw hwu hwv
      exact hh.trans (ENNReal.ofReal_le_ofReal (hMC.trans (le_mul_of_one_le_right hC.le hT)))
  · apply c3Hol_all_words_holder hs.2.1 hint (by simpa [Q] using cr)
    · have hh := (hgHolder.2 true).trans (ENNReal.ofReal_le_ofReal (hn.2.trans (mul_le_mul_of_nonneg_right hRC hT0)))
      simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,ite_true] using hh
    · have hh := (hgHolder.2 false).trans (ENNReal.ofReal_le_ofReal (hn.2.trans (mul_le_mul_of_nonneg_right hRC hT0)))
      simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,Bool.false_eq_true,ite_false] using hh
    · intro w hw hwu hwv
      have hh := c3Hol_mixed_holder hM hell huLen hvLen hγ0 hγ1 hs.2.1 hint
        (by simpa [Q] using cr) (by simpa [Q] using creg.2.1) heq.2.2 bR w hw hwu hwv
      exact hh.trans (ENNReal.ofReal_le_ofReal (hMC.trans (le_mul_of_one_le_right hC.le hT)))

end CriticalCollapse.GtChain176
