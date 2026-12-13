module

public import CriticalCollapse.Proofs.RrChainD.FirstStripPrescribedFiniteData
public import CriticalCollapse.Proofs.RrChainD.FirstStripFiniteSweepScalar
public import CriticalCollapse.Proofs.RrChainD.FirstStripPrescribedPowerTrace
public import CriticalCollapse.Proofs.RrChainD.FirstStripRawFirstOrderTransport

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set Geom NCData Elem LocRi191 Gcc258 RrChainA RrChainC RrChainB B0 MiscBGB Ri211 DoubleNull
  GammaCe GarfExact Rij276 EpsChainB

/-- RR64B-CLOSE §§4.3–4.5. On the prescribed mixed development with
the covered Region I component, the raw first strip carries the two
logarithmic lapse estimates and the second incoming radius estimate.
The physical signed anomaly is kept at the exact outgoing endpoint. -/
theorem rr64b1_prescribedRawTransport {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∃ E > 0,
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0:ℝ) (min E (eps1 uIn)),
      let t := uEps eps
      let vCap := vCurveEps c Λ eps t
      let d := cEps c eps
      let I := regionIEps uIn t c Λ eps
      let a := phiCenterLog d
      uIn < t → t < vCap →
      ∀ X η : ℝ, ∀ (XL : ℝ → ℝ × ℝ × ℝ) (Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ),
      MixedData 3 Λ uIn t X η a XL Ω₀ r₀ φ₀ →
      ∀ M : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
        centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
        (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
      IsMaximalBackwardDevelopment M → I ⊆ M.domain →
      (∀ v ∈ Icc t vCap, M.radius (t,v) = bgSourceRadius hn hΛ uIn (t,v) ∧
        M.scalar (t,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (t,v))) →
      let S := firstStrip c Λ uIn eps
      let α := d^2
      let b := 1-α
      let m := 1/(2*b)
      let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
      let P := F '' S
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      let ρ := M.radius ∘ w
      let Φ := M.scalar ∘ w
      let O := fun q => M.lapse (w q)/(b*(-(w q).2)^(b-1))
      0 < c →
      kM uIn t vCap ⊆ M.domain ∧ IsDoubleNullSolution 3 Λ P O ρ Φ ∧
      ∃ R : NonCollapsingSolutionData t vCap eps Λ,
        R.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧ R.domainEps = I ∧
        EqOn M.lapse R.OmegaEpsSq I ∧ EqOn M.radius R.radiusEps I ∧ EqOn M.scalar R.phiEps I ∧
        let h₁ := fun V : ℝ =>
          let v := negativePowerChart b⁻¹ V
          (2*m*|v|^α)*(if t < v then eps*(2-eps)*
            (partialV R.domain (partialV R.domain R.radius) (t,v)/partialV R.domain R.radius (t,v))
            else 0)
        ∀ q ∈ P,
          let uC := uCurve d Λ (negativePowerChart b⁻¹ q.2)
          |partialU P (fun z => Real.log (O z)) q| ≤ C*|q.1|^(-1:ℝ) ∧
          |partialU P (partialU P ρ) q| ≤ C*|q.1| ∧
          |partialV P (fun z => Real.log (O z)) q-h₁ q.2| +
            |partialV P (fun z => Real.log (O z)) (uC,q.2)-h₁ q.2| ≤
              C*(|q.1|^(α+1)+|q.2|^(m-1)*|uC|^(-(1/2):ℝ)) := by
  obtain ⟨A,hA,UD,hUD,ED,hED,HD⟩ := rr64b1_prescribedFiniteData hn hΛ
  obtain ⟨T,hT,UT,hUT,ET,hET,HT⟩ := rr64b1_prescribedPowerTrace hn hΛ
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨EI,hEI,_,HI⟩ := firstStrip_perturbedIndexWindow (n:ℝ) hn'
  have hcB := b0c_sq_eq n hn
  have hcB' : b0c n ^ 2 = 1-1/(2*(n:ℝ)) := by rw [hcB]; field_simp [show (n:ℝ) ≠ 0 by positivity]
  obtain ⟨US,hUS,ES,hES,L,hL,Cγ,hCγ,Cr,hCr,gl,hgl,gh,hgh,lo,hlo,hi,hhi,B,hB,HS⟩ :=
    rr64b1_finiteMixedSweepScalar n (b0c n) Λ A hn hcB' (b0Par_c_pos n hn) hΛ hA
  obtain ⟨C,hC,HC⟩ := rr64b1_rawFirstOrderTransport (b0c n) Λ hi B B T hΛ hhi.le hB.le hB.le hT.le
  let U := min (min UD UT) (min US 1)
  let E := min (min ED ET) (min ES EI)
  refine ⟨C,hC,U,lt_min (lt_min hUD hUT) (lt_min hUS one_pos),
    E,lt_min (lt_min hED hET) (lt_min hES hEI),?_⟩
  intro c hc uIn hu eps he t vCap d I a hIn hTop X η XL Ω₀ r₀ φ₀ hMix M hMax hI hTrace
    S α b m F P w ρ Φ O hc₀
  have hcEq : c = b0c n := by
    have hbc := b0Par_c_pos n hn
    have hs : (c-b0c n)*(c+b0c n) = 0 := by
      nlinarith only [hc.trans hcB.symm]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right (add_pos hc₀ hbc).ne')
  subst c
  have huD : uIn ∈ Ico (-UD) 0 :=
    ⟨(neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))).trans hu.1,hu.2⟩
  have huT : uIn ∈ Ico (-UT) 0 :=
    ⟨(neg_le_neg ((min_le_left _ _).trans (min_le_right _ _))).trans hu.1,hu.2⟩
  have huS : uIn ∈ Ico (-US) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1,hu.2⟩
  have hu₁ : -1 ≤ uIn := (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))).trans hu.1
  have heD : eps ∈ Ioo (0:ℝ) (min ED (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min ((min_le_left _ _).trans (min_le_left _ _)) le_rfl)⟩
  have heT : eps ∈ Ioo (0:ℝ) (min ET (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min ((min_le_left _ _).trans (min_le_right _ _)) le_rfl)⟩
  have heS : eps ∈ Ioo (0:ℝ) ES :=
    ⟨he.1,he.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have heI : eps ≤ EI := he.2.le.trans
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ht := uEps_neg he.1
  obtain ⟨ha,ha₁,_,_,_⟩ := HI (b0c n) hcB' eps ⟨he.1.le,heI⟩
  have hCap : vCap ≤ X := (M.sub (hI (show (t,vCap) ∈ I from
    ⟨hIn.le,le_rfl,hTop.le,le_rfl⟩))).2.2.2
  obtain ⟨hIRad,hRows⟩ := HD (b0c n) hcB uIn huD eps heD hIn hTop X η XL Ω₀ r₀ φ₀
    hMix M hMax hI hTrace
  obtain ⟨hCov,hSub,hDiff,hSol,_,_,hP⟩ :=
    HS eps heS uIn huS X η hIn hCap a XL Ω₀ r₀ φ₀ hMix M hMax hI (fun u hu' => by
      obtain ⟨hz,_,hU,hV,hθ,hR,hRu,hRv,hγ⟩ := hRows u hu'
      exact ⟨(hIRad _ hz).2,hU,hV,hθ,hR,hRv,hRu,hγ⟩)
      (fun p hp => (hIRad p hp).1)
  obtain ⟨R,hRD,hRI,hO,hR,hΦ,hTraceP⟩ := HT (b0c n) hcB uIn huT eps heT hIn hTop X η XL Ω₀ r₀ φ₀
    hMix M hMax hI hTrace hSub hDiff
  refine ⟨hCov,hSol,R,hRD,hRI,hO,hR,hΦ,?_⟩
  intro h₁
  have hSol₂ : IsDoubleNullSolution 2 Λ P O ρ Φ :=
    ⟨by norm_num,hSol.2.1,hSol.2.2.1.of_le (by norm_num),hSol.2.2.2.1.of_le (by norm_num),
      hSol.2.2.2.2.1.of_le (by norm_num),hSol.2.2.2.2.2⟩
  exact HC eps ha ha₁ uIn t hu₁ hIn ht O ρ Φ h₁ hSol₂
    (fun q hq => by
      obtain ⟨_,_,hρl,hρu,hρdu,_,_,_,_,_,hOu,hΦu,hΦv,_⟩ := hP q hq
      have hOpos : 0 < O q := hSol.2.2.2.2.2.1 q hq
      have hρnonneg : 0 ≤ ρ q := (by positivity : 0 ≤ |q.1|/4).trans hρl
      refine ⟨?_,?_,hρdu,hΦu,hΦv⟩
      · change |O q| ≤ hi*|q.1|^α
        rw [abs_of_pos hOpos]
        exact hOu
      · change |ρ q| ≤ |q.1|
        rw [abs_of_nonneg hρnonneg]
        exact hρu)
    (fun u hu' => by
      let V := negativePowerChart b (vCurveEps (b0c n) Λ eps u)
      change |partialU P (fun z => Real.log (O z)) (u,V)| ≤ T*|u|^(-1:ℝ) ∧
        |partialU P (partialU P ρ) (u,V)| ≤ T*|u| ∧
        |partialV P (fun z => Real.log (O z)) (u,V)-h₁ V| ≤ T*|V|^(m-1)*|u|^(-(1/2):ℝ)
      have hV : V = (F (u,vCurve d Λ u)).2 := by
        dsimp only [V,F]
        rw [Eps290.vCurveEps_eq_vCurve]
      rw [hV]
      exact hTraceP u hu')

end CriticalCollapse.RrChainD
