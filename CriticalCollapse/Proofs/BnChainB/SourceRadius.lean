module

public import CriticalCollapse.Proofs.BnChainB.Radius
public import CriticalCollapse.Proofs.BnChainB.FamilyFirstU

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Geom

/-- Graph node BNCD-R, actual source-radius application (BNCD-CLOSE
§3.2). The complete BN-05 conclusion is retained. The unchanged
outgoing radius datum and source coordinate derive the cone derivative;
background positivity and parameter-chart continuity derive its positive
compact minimum. The full derivative/radius/off-centre conclusion then
follows by the landed BND-POSp propagation theorem. No outgoing derivative
equality, arbitrary positive boundary profile or perturbed-parameter
continuity is assumed. -/
theorem bncdR_source_family
    {E : Set ℝ} {Λ uIn εstar κ₁ : ℝ} {X a₀ : ℝ → ℝ}
    {I J : ℝ → Set ℝ} {χ : ℝ → ℝ → ℝ}
    {Dmax cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hE : IsCompact E) (huIn : uIn ∈ Ioo (-1 : ℝ) 0)
    (hRange : E ⊆ Ioo (0 : ℝ) (min εstar (Elem.eps1 uIn)))
    (hX : ∀ ε ∈ E, Elem.uEps ε < X ε)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εstar,
      kM uIn (Elem.uEps ε) (X ε) ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ
        (paperChartDomain (I ε) (J ε) (χ ε) (kM uIn (Elem.uEps ε) (X ε)))
        (paperChartLapse (J ε) (χ ε) (Ω ε))
        (paperChartField (χ ε) (r ε)) (paperChartField (χ ε) (φ ε)) ∧
      (∀ p ∈ cone ε, Ω ε p = Ωd ε p ∧ r ε p = rd ε p ∧ φ ε p = φd ε p) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p = 0 ∧ Ω ε p = 1 ∧
        partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p = 1/2 ∧
        hawkingMass Λ (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p = 0 ∧
        φ ε p = (1-ε)*a₀ p.1) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε),
        0 < partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV
        (paperChartDomain (I ε) (J ε) (χ ε) (kM uIn (Elem.uEps ε) (X ε)))
        (paperChartField (χ ε) (r ε)) p))
    {Dbg : Set (ℝ × ℝ)} {Ωbg rbg φbg : ℝ × ℝ → ℝ} {x : ℝ → ℝ → ℝ}
    (hΛ : Λ < 0) (hbackground : IsDoubleNullSolution 3 Λ Dbg Ωbg rbg φbg)
    (hBgSlope : ∀ p ∈ Dbg, 0 < partialV Dbg rbg p)
    (hx : ∀ ε ∈ E, ContDiffOn ℝ 1 (x ε) (Icc (Elem.uEps ε) (X ε)))
    (hxpos : ∀ ε ∈ E, ∀ ξ ∈ Icc (Elem.uEps ε) (X ε),
      0 < derivWithin (x ε) (Icc (Elem.uEps ε) (X ε)) ξ)
    (hmap : ∀ ε ∈ E, ∀ ξ ∈ Icc (Elem.uEps ε) (X ε), (Elem.uEps ε,x ε ξ) ∈ Dbg)
    (hChartC0 : ContinuousOn (fun p : ℝ × ℝ =>
      x p.1 ((1-p.2)*Elem.uEps p.1+p.2*X p.1)) (E ×ˢ Icc (0 : ℝ) 1))
    (hChartC1 : ContinuousOn (fun p : ℝ × ℝ =>
      derivWithin (x p.1) (Icc (Elem.uEps p.1) (X p.1))
        ((1-p.2)*Elem.uEps p.1+p.2*X p.1)) (E ×ˢ Icc (0 : ℝ) 1))
    (hCone : ∀ ε ∈ E, ∀ ξ ∈ Icc (Elem.uEps ε) (X ε), (Elem.uEps ε,ξ) ∈ cone ε)
    (hRadiusData : ∀ ε ∈ E, ∀ ξ ∈ Icc (Elem.uEps ε) (X ε),
      rd ε (Elem.uEps ε,ξ) = rbg (Elem.uEps ε,x ε ξ)) :
    ∃ m > 0, ∀ ε ∈ E, ∀ p ∈ kM uIn (Elem.uEps ε) (X ε),
      m ≤ partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p ∧
      m*(p.2-p.1) ≤ r ε p ∧ ∀ δ > 0, δ ≤ p.2-p.1 → m*δ ≤ r ε p := by
  have hu : ∀ ε ∈ E, uIn < Elem.uEps ε := by
    intro ε hε
    exact ((Elem.bn01_between_iff huIn.2 huIn.1 (hRange hε).1).mpr
      ((hRange hε).2.trans_le (min_le_right _ _))).1
  have hεstar : ∀ ε ∈ E, ε ∈ Ioo (0 : ℝ) εstar := fun ε hε =>
    ⟨(hRange hε).1,(hRange hε).2.trans_le (min_le_left _ _)⟩
  obtain ⟨c₀,hc₀,hB⟩ := hBn05
  let g := fun ε ξ => partialV Dbg rbg (Elem.uEps ε,x ε ξ)*
    derivWithin (x ε) (Icc (Elem.uEps ε) (X ε)) ξ
  have hblend (ε z : ℝ) (hε : ε ∈ E) (hz : z ∈ Icc (0 : ℝ) 1) :
      (1-z)*Elem.uEps ε+z*X ε ∈ Icc (Elem.uEps ε) (X ε) := by
    constructor <;> nlinarith [hX ε hε,hz.1,hz.2]
  have huc : ContinuousOn (fun p : ℝ × ℝ => Elem.uEps p.1) (E ×ˢ Icc (0 : ℝ) 1) :=
    (Elem.bn01_continuousOn.mono (fun ε hε => (hRange hε).1)).comp
      continuousOn_fst (fun _ hp => hp.1)
  have hparam := huc.prodMk hChartC0
  have hparamMap : MapsTo (fun p : ℝ × ℝ =>
      (Elem.uEps p.1,x p.1 ((1-p.2)*Elem.uEps p.1+p.2*X p.1)))
      (E ×ˢ Icc (0 : ℝ) 1) Dbg :=
    fun p hp => hmap p.1 hp.1 _ (hblend p.1 p.2 hp.1 hp.2)
  have hg : ContinuousOn (fun p : ℝ × ℝ =>
      g p.1 ((1-p.2)*Elem.uEps p.1+p.2*X p.1)) (E ×ˢ Icc (0 : ℝ) 1) :=
    (((Calc.contDiffOn_partialV hbackground.2.1 hbackground.2.2.2.1).continuousOn.comp
      hparam hparamMap).mul hChartC1)
  have hgpos : ∀ ε ∈ E, ∀ ξ ∈ Icc (Elem.uEps ε) (X ε), 0 < g ε ξ :=
    fun ε hε ξ hξ => mul_pos (hBgSlope _ (hmap ε hε ξ hξ)) (hxpos ε hε ξ hξ)
  apply bncdR_propagation (a := fun ε u => (1-ε)*a₀ u) hΛ hE hX hu hg hgpos
    (fun ε hε => (hB ε (hεstar ε hε)).2.1)
  · intro ε hε p hp heq
    have hh := (hB ε (hεstar ε hε)).2.2.2.2.1 p ⟨hp,heq⟩
    exact ⟨hh.1,hh.2.2.1,hh.2.1,hh.2.2.2.2⟩
  · intro ε hε ξ hξ
    let I := Icc (Elem.uEps ε) (X ε)
    have hI := uniqueDiffOn_Icc (hX ε hε)
    have heq : ∀ y ∈ I, r ε (Elem.uEps ε,y) = rbg (Elem.uEps ε,x ε y) := by
      intro y hy
      exact ((hB ε (hεstar ε hε)).2.2.2.1 _ (hCone ε hε y hy)).2.1.trans
        (hRadiusData ε hε y hy)
    have hd := (hx ε hε).differentiableOn (by norm_num) ξ hξ
    have hpath := (hasDerivWithinAt_const ξ I (Elem.uEps ε)).prodMk hd.hasDerivWithinAt
    have hbg := (hbackground.2.2.2.1.differentiableOn (by norm_num)
      (Elem.uEps ε,x ε ξ) (hmap ε hε ξ hξ)).hasFDerivWithinAt.comp_hasDerivWithinAt
        ξ hpath (hmap ε hε)
    have hcoef : fderivWithin ℝ rbg Dbg (Elem.uEps ε,x ε ξ)
        (0,derivWithin (x ε) I ξ) = g ε ξ := by
      rw [show ((0 : ℝ),derivWithin (x ε) I ξ) =
        derivWithin (x ε) I ξ • ((0 : ℝ),1) by simp,map_smul]
      simp only [smul_eq_mul,g,partialV,mul_comm,I]
    rw [hcoef] at hbg
    exact (hbg.congr (fun y hy => heq y hy) (heq ξ hξ)).derivWithin (hI ξ hξ)

end CriticalCollapse.BnChainB
