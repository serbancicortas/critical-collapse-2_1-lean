module

public import CriticalCollapse.Proofs.RrChainD.FirstStripFiniteSweepGeometry
public import CriticalCollapse.Proofs.RrChainD.FirstStripFinitePowerGeometry
public import CriticalCollapse.Proofs.RrChainD.FirstStripFiniteScalarRows

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set MeasureTheory NCData Elem EpsChainB RrChainC Geom Riixi300 LocRi191 DoubleNull Rrx294 Gcc258

/-- RR-64-B1 (B1-A1–A4, B1-C0 and B1-phi). The finite matching
data and mixed continuation give the energies, geometry and three scalar
estimates on the same actual first-strip power image. -/
theorem rr64b1_finiteMixedSweepScalar
    (n : ℕ) (c Λ A : ℝ) (hn : 4 ≤ n) (hc : c^2 = 1-1/(2*(n:ℝ)))
    (hc₀ : 0 < c) (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, ∃ E₀ > 0, ∃ L > 0, ∃ Cγ > 0, ∃ Cr > 0,
    ∃ gl > 0, ∃ gh > 0, ∃ lo > 0, ∃ hi > 0, ∃ B > 0,
      ∀ eps ∈ Ioo (0:ℝ) E₀, ∀ uIn ∈ Ico (-U) 0, ∀ X η : ℝ,
        let t := uEps eps
        let d := cEps c eps
        let I := regionIEps uIn t c Λ eps
        let S := firstStrip c Λ uIn eps
        let P := kM uIn t X
        let vCap := vCurveEps c Λ eps t
        uIn < t → vCap ≤ X →
        ∀ (a₀ : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ) (Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ),
        MixedData 3 Λ uIn t X η a₀ XL Ω₀ r₀ φ₀ →
        ∀ M : BackwardDevelopment 3 Λ P (dataM uIn t X)
          centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
          (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
        IsMaximalBackwardDevelopment M → I ⊆ M.domain →
        (∀ u ∈ Icc uIn t, let z := (u,vCurve d Λ u)
          let ν := partialV M.domain M.radius z
          let θ := Model2.renormDvPhi M.domain M.radius M.scalar z
          let β := 2-alphaC d
          1/4 ≤ ν ∧
          |partialU M.domain M.scalar z-(-d/u)*(1-Real.sqrt (z.2/u))| ≤
            A*|u|^(1-alphaC d+alphaC d/(2*d^2)) ∧
          |partialV M.domain M.scalar z-d/(|z.2|+Real.sqrt (u*z.2))| ≤ A*|u|^(1-alphaC d) ∧
          abs (θ^2*ν-d^2 / |z.2|) ≤ A*(|u|^β*|z.2|^(-1:ℝ)) ∧
          |M.radius z-(z.2-u)/2| ≤ A*|u|^3 ∧
          |ν-1/2| ≤ A*|u|^β ∧
          |partialU M.domain M.radius z+1/2| ≤ A*|u|^2 ∧
          |Real.log (M.lapse z/ν) - (Real.log 2 - 2*d^2*Real.log (4*Real.sqrt (z.2/u)))| ≤ A*|u|^β) →
        (∀ p ∈ I, (p.2-p.1)/4 ≤ M.radius p) →
        let a := d^2
        let b := 1-a
        let m := 1/(2*b)
        let β := 2-alphaC d
        let K := (curveCoeffEps c Λ eps)^b
        let VC := fun u : ℝ => -(K*|u|^β)
        let uC := fun W : ℝ => -(|W|/K)^(1/β)
        let D := M.domain
        let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
        let E := F '' S
        let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
        let θ := fun v => Real.sqrt (M.radius (uCurve d Λ v,v)) *
          partialV D M.scalar (uCurve d Λ v,v)/partialV D M.radius (uCurve d Λ v,v)
        let φC := fun u => M.scalar (u,vCurve d Λ u)
        let R := M.radius ∘ w
        let Φ := M.scalar ∘ w
        let O := fun q => M.lapse (w q)/(b*(-(w q).2)^(b-1))
        let γ := Model2.renormLapse D M.lapse M.radius
        let ψ := fun q => M.scalar (w q)-phiA d Λ θ φC (w q)
        let f := partialU E ψ
        let g := partialV E ψ
        kM uIn t vCap ⊆ D ∧ S ⊆ D ∧ UniqueDiffOn ℝ S ∧
          IsDoubleNullSolution 3 Λ E O R Φ ∧
          (∀ p ∈ S,
            |γ p/gammaA d Λ p-1| ≤ Cγ*|p.1|^β ∧
            ∃ e : ℝ, |e| ≤ Cr*|p.1|^β ∧ partialV D M.radius p = dvRA d Λ p*(1+e)) ∧
          (∀ q ∈ E, let Q := {z : ℝ × ℝ | z.1 ∈ Icc q.1 (uC q.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ q.2}
            (∫ V in VC q.1..q.2, (g (q.1,V))^2) +
              (∫ z in Q, |z.1|⁻¹*(g z)^2 ∂(volume.prod volume)) ≤ (1/2)*|q.1|^(RiiEps.energyOne m) ∧
            (∫ x in q.1..uC q.2, |x|^a*(f (x,q.2))^2) ≤ (1/2)*|q.1|^(RiiEps.energyTwo m)) ∧
          ∀ q ∈ E,
            let W := |q.1|^(a+2)+|q.2|^(2*m-1)
            let G := (|q.1|^2+|q.2|^(2*m-1)*|q.1|^(-a))⁻¹
            |R q-|q.1|/2| ≤ L*|q.1|^(a+2) ∧
            |partialU E R q+1/2| ≤ L*|q.1|^2 ∧
            |q.1|/4 ≤ R q ∧ R q ≤ |q.1| ∧ |partialU E R q| ≤ 1 ∧
            gl*G ≤ γ (w q) ∧ γ (w q) ≤ gh*G ∧
            lo*W ≤ partialV E R q ∧ partialV E R q ≤ hi*W ∧
            lo*|q.1|^a ≤ O q ∧ O q ≤ hi*|q.1|^a ∧
            abs (partialU E Φ q-d/|q.1|) ≤ B*|q.1|^(1-alphaC d) ∧
            |partialV E Φ q| ≤ B*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ)+|q.1|^(a+1)) ∧
            |partialU E (partialV E Φ) q| ≤
              B*(|q.2|^(m-1)*|q.1|^(-(3/2):ℝ)+|q.1|^a) := by
  obtain ⟨US,hUS,ES,hES,G₀,hG₀,L,hL,Cγ,hCγ,Cr,hCr,HS⟩ :=
    rr64b1_finiteMixedSweepGeometry n c Λ A hn hc hc₀ hΛ hA
  obtain ⟨UC,hUC,EC,hEC,gl,hgl,gh,hgh,lo,hlo,hi,hhi,HC⟩ :=
    rr64b1_finitePowerGeometry n c Λ L hn hc hΛ
  let M₀ := max L hi
  have hM₀ : 0 ≤ M₀ := hL.le.trans (le_max_left _ _)
  obtain ⟨UP,hUP,EP,hEP,B,hB,HP⟩ := rr64b1_finitePowerScalarRows n c Λ A M₀ hn hc hΛ hA.le hM₀
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨EI,hEI,_,HI⟩ := firstStrip_perturbedIndexWindow (n:ℝ) hn'
  obtain ⟨UT,hUT,HT⟩ := firstStrip_continuationBoundary hΛ
  obtain ⟨UD,hUD,HD⟩ := firstStrip_compactPastCover hΛ
  let U := min (min US UC) (min UP (min (min UT UD) (min 1 (1/(2*L)))))
  let e := min (min ES EC) (min EP EI)
  refine ⟨U,lt_min (lt_min hUS hUC) (lt_min hUP (lt_min (lt_min hUT hUD) (lt_min one_pos (by positivity)))),
    e,lt_min (lt_min hES hEC) (lt_min hEP hEI),L,hL,Cγ,hCγ,Cr,hCr,
    gl,hgl,gh,hgh,lo,hlo,hi,hhi,B,hB,?_⟩
  intro eps he uIn hu X η t d I S P vCap hIn hCap a₀ XL Ω₀ r₀ φ₀ hMix M hMax hI hData hIRad
    a b m β K VC uC D F E w θ φC R Φ O γ ψ f g
  have hu' {x : ℝ} (hx : U ≤ x) : uIn ∈ Ico (-x) 0 :=
    ⟨(neg_le_neg hx).trans hu.1,hu.2⟩
  have he' {x : ℝ} (hx : e ≤ x) : eps ∈ Ioo (0:ℝ) x := ⟨he.1,he.2.trans_le hx⟩
  have huS := hu' ((min_le_left _ _).trans (min_le_left _ _))
  have huC := hu' ((min_le_left _ _).trans (min_le_right _ _))
  have huP := hu' ((min_le_right _ _).trans (min_le_left _ _))
  have heS := he' ((min_le_left _ _).trans (min_le_left _ _))
  have heC := he' ((min_le_left _ _).trans (min_le_right _ _))
  have heP := he' ((min_le_right _ _).trans (min_le_left _ _))
  have heI := he' ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hCov,hSub,hDiff,hGeometry,hEnergy⟩ :=
    HS eps heS uIn huS X η hIn hCap a₀ XL Ω₀ r₀ φ₀ hMix M hMax hI hData hIRad
  have hRewrite : F '' (S ∩ D) = E := by rw [inter_eq_left.mpr hSub]
  have hEnergies (q : ℝ × ℝ) (hq : q ∈ E) :
      let Q := {z : ℝ × ℝ | z.1 ∈ Icc q.1 (uC q.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ q.2}
      (∫ V in VC q.1..q.2, (g (q.1,V))^2) +
        (∫ z in Q, |z.1|⁻¹*(g z)^2 ∂(volume.prod volume)) ≤ (1/2)*|q.1|^(RiiEps.energyOne m) ∧
      (∫ x in q.1..uC q.2, |x|^a*(f (x,q.2))^2) ≤ (1/2)*|q.1|^(RiiEps.energyTwo m) := by
    obtain ⟨p,hp,rfl⟩ := hq
    have hh := hEnergy p hp
    change
      (∫ V in VC p.1..(F p).2, (partialV (F '' (S ∩ D)) ψ (p.1,V))^2) +
        (∫ z in {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC (F p).2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ (F p).2},
          |z.1|⁻¹*(partialV (F '' (S ∩ D)) ψ z)^2 ∂(volume.prod volume)) ≤ (1/2)*|p.1|^(RiiEps.energyOne m) ∧
      (∫ x in p.1..uC (F p).2, |x|^a*(partialU (F '' (S ∩ D)) ψ (x,(F p).2))^2) ≤
        (1/2)*|p.1|^(RiiEps.energyTwo m) at hh
    rwa [hRewrite] at hh
  obtain ⟨hSolE,hPower⟩ := HC eps heC uIn huC hSub hDiff M.solution (fun p hp => by
    obtain ⟨hWeakΓ,hWeakR,_,_,hSize,hU,_,_⟩ := hGeometry p hp
    exact ⟨hWeakΓ,hWeakR,hSize,hU⟩)
  obtain ⟨ha,ha₁,_,_,_⟩ := HI c hc eps ⟨he.1.le,heI.2.le⟩
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have hUTD : U ≤ min (min UT UD) (min 1 (1/(2*L))) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hU₁ : U ≤ 1 := hUTD.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUL : U ≤ 1/(2*L) := hUTD.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hScale (p : ℝ × ℝ) (hp : p ∈ S) (k : ℝ) (hk : 1 ≤ k) :
      L*|p.1|^k ≤ 1/2 := by
    have hp₀ := hp.1.2.1.trans_lt (uEps_neg he.1)
    have hpU : |p.1| ≤ U := by rw [abs_of_neg hp₀]; exact neg_le.mp (hu.1.trans hp.1.1)
    calc
      _ ≤ L*|p.1|^ (1:ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hp₀.ne)
          (hpU.trans hU₁) hk) hL.le
      _ ≤ L*(1/(2*L)) := by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left (hpU.trans hUL) hL.le
      _ = 1/2 := by field_simp [hL.ne']
  have hRadius (q : ℝ × ℝ) (hq : q ∈ E) :
      |q.1|/4 ≤ R q ∧ R q ≤ |q.1| ∧ |R q-|q.1|/2| ≤ M₀*|q.1|^(a+2) ∧
      |partialU E R q| ≤ 1 ∧ |partialV E R q| ≤ M₀*(|q.1|^(a+2)+|q.2|^(2*m-1)) := by
    obtain ⟨p,hp,rfl⟩ := hq
    have hpV := firstStrip_negativeOutgoing hΛ he.1 hd p hp
    have hInv : w (F p) = p := by
      dsimp only [F,w]
      rw [negativePowerChart_inverse (sub_pos.mpr ha₁).ne' hpV]
    have H := hPower (F p) (mem_image_of_mem F hp)
    have hr := hGeometry p hp
    have hSize := (abs_le.mp hr.2.2.2.2.1).2
    have ha₀ : 0 ≤ a := sq_nonneg d
    have hSmall := hScale p hp (a+1) (by linarith only [ha₀])
    have hx := abs_pos.mpr (hp.1.2.1.trans_lt (uEps_neg he.1)).ne
    have hSizeSmall : L*|p.1|^(a+2) ≤ |p.1|/2 := by
      rw [show a+2 = (a+1)+1 by ring,Real.rpow_add hx,Real.rpow_one,← mul_assoc]
      nlinarith only [mul_le_mul_of_nonneg_right hSmall hx.le]
    have hUbound : |partialU E R (F p)| ≤ 1 := by
      have hSmallU : L*|(F p).1|^2 ≤ 1/2 := by
        simpa only [Real.rpow_two,F,Prod.fst] using hScale p hp 2 (by norm_num)
      have hU : |partialU E R (F p)+1/2| ≤ 1/2 := H.2.1.trans hSmallU
      exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hU).1,(abs_le.mp hU).2])
    have hVpos : 0 ≤ partialV E R (F p) := (show 0 ≤ lo*(|(F p).1|^(a+2)+|(F p).2|^(2*m-1)) from by positivity).trans H.2.2.2.2.1
    refine ⟨?_,?_,H.1.trans (mul_le_mul_of_nonneg_right (le_max_left L hi) (by positivity)),hUbound,?_⟩
    · change |p.1|/4 ≤ M.radius (w (F p))
      rw [hInv]
      exact hr.2.2.1
    · change M.radius (w (F p)) ≤ |p.1|
      rw [hInv]
      linarith only [hSize,hSizeSmall]
    · rw [abs_of_nonneg hVpos]
      exact H.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right L hi) (by positivity))
  obtain ⟨_,hMeet,_,_,_,_⟩ := HD c eps he.1 ha uIn
    (hu' (hUTD.trans ((min_le_left _ _).trans (min_le_right _ _)))) X hCap
  change I ∩ S = curveEps uIn t c Λ eps at hMeet
  obtain ⟨_,hAbove⟩ := HT c eps he.1 ha uIn
    (hu' (hUTD.trans ((min_le_left _ _).trans (min_le_left _ _)))) hIn
  have hScalar := HP eps heP uIn huP hIn hSub hDiff M.solution (fun u hu' => by
    obtain ⟨hν,hU,hV,hθ,_,_,_,_⟩ := hData u hu'
    have hCurve : (u,vCurve d Λ u) ∈ curveEps uIn t c Λ eps :=
      ⟨hu'.1,hu'.2,congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps).symm u⟩
    have hp := hMeet.symm ▸ hCurve
    refine ⟨M.positive _ (hI hp.1) (hAbove _ hp.2).ne,hν,hU,hV,?_⟩
    change abs (θ (vCurve d Λ u)^2*partialV D M.radius (u,vCurve d Λ u) -
      a/|vCurve d Λ u|) ≤ A*(|u|^β*|vCurve d Λ u|^(-1:ℝ))
    dsimp only [θ]
    rw [Riid288.uCurve_vCurve (sq_pos_of_ne_zero hd) hΛ (hu'.2.trans_lt (uEps_neg he.1))]
    exact hθ) hRadius
    (fun q hq => (hEnergies q hq).1)
  refine ⟨hCov,hSub,hDiff,hSolE,fun p hp => ?_,hEnergies,fun q hq => ?_⟩
  · obtain ⟨_,_,_,_,_,_,hΓ,hr⟩ := hGeometry p hp
    exact ⟨hΓ,hr⟩
  · obtain ⟨hSize,hU,hγl,hγu,hVl,hVu,hOl,hOu⟩ := hPower q hq
    obtain ⟨hrl,hru,_,hdu,_⟩ := hRadius q hq
    exact ⟨hSize,hU,hrl,hru,hdu,hγl,hγu,hVl,hVu,hOl,hOu,hScalar q hq⟩

end CriticalCollapse.RrChainD
