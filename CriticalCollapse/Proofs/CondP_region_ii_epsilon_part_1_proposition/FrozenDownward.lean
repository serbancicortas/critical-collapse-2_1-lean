module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FrozenPhysicalPartners
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FrozenNativeProjection
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FrozenPrintedRows
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FrozenBoundAssembly
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.IncomingComparison
import CriticalCollapse.Proofs.FrontierSEG2.Main
import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry

@[expose] public section
namespace CriticalCollapse.Cond
open Set B0 B0x287 Elem Geom NCData Rrx294 FirstStripCorrected
open scoped Classical
set_option autoImplicit false

/-- The corrected frozen Proposition 6.4 follows from its native interface. -/
theorem firstStrip_frozen_of_native (native : Skel.P_region_ii_epsilon_part_1_proposition) :
    RegionIIEpsilonPart1Corrected := by
  intro n hn c hc hcn Λ hΛ Cbg hCbg
  have hsq := hcn.trans (b0c_sq_eq n hn).symm
  have eq : c = b0c n := by
    have z : (c-b0c n)*(c+b0c n)=0 := by nlinarith only [hsq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (add_pos hc (b0Par_c_pos n hn)).ne')
  subst c
  obtain ⟨ηa,hηa,Run⟩ := firstStrip_frozenNativeProjection native hn hΛ
  obtain ⟨Ub,hUb,Eb,hEb,B,hB,Basic⟩ := firstStrip_correctedFrozenBasicEstimates_of_riiE1E
    FrontierSEG2.riiE1E n hn _ hc hcn Λ hΛ
  obtain ⟨Up,hUp,Ep,hEp,Partners⟩ := firstStrip_frozenPhysicalPartners n hn _ hc hcn Λ hΛ
  obtain ⟨Ud,hUd,Dom⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  refine ⟨min ηa 1,lt_min hηa zero_lt_one,?_⟩
  intro η hη
  obtain ⟨A,hA,Ua,hUa,V,hV,Run⟩ := Run η ⟨hη.1,hη.2.le.trans (min_le_left _ _)⟩ Cbg hCbg
  obtain ⟨Ui,hUi,Ei,hEi,In⟩ := firstStrip_frozenIncomingComparison hn hΛ
    ⟨hη.1,hη.2.le.trans (min_le_right _ _)⟩ A hA
  let U := min Ua (min Ub (min Up (min Ud Ui)))
  let C := max B A
  refine ⟨U,V,C,lt_min hUa (lt_min hUb (lt_min hUp (lt_min hUd hUi))),hV,hB.trans_le (le_max_left _ _),?_⟩
  intro a ha V₀ hV₀ Ω rb φb ΩV rV φV bg
  have cone {Z : ℝ} (hz : U ≤ Z) : a ∈ Ico (-Z) 0 := ⟨(neg_le_neg hz).trans ha.1,ha.2⟩
  have dom := Dom _ hcn a (cone (by simp [U,min_le_iff]))
  obtain ⟨ea,hea,cap,cap₁,Run⟩ := Run a (cone (min_le_left _ _)) V₀ hV₀ Ω rb φb ΩV rV φV bg
  obtain ⟨Bin,hBin,Basic⟩ := Basic a (cone (by simp [U,min_le_iff]))
  obtain ⟨K,hK,In⟩ := In a (cone (by simp [U,min_le_iff])) V₀ hV₀.1 _ _ _ _ _ _ _ bg
  let e := min ea (min Eb (min Ep Ei))
  refine ⟨e,max Bin K,lt_min hea (lt_min hEb (lt_min hEp hEi)),hBin.trans_le (le_max_left _ _),?_⟩
  intro ε he t d αε α N m DB Pbg DBV P OB R F I S D pow T
  have heA : ε ∈ Ioo 0 ea := ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have cut {E : ℝ} (le : e ≤ E) : ε ∈ Ioo 0 (min E (eps1 a)) :=
    ⟨he.1,lt_min (he.2.trans_le le) (heA.2.trans_le cap)⟩
  obtain ⟨hD,htw,eqS,sub,ud,O,r,f,sol,cen,tr,pos,ana⟩ := Run ε heA
  obtain ⟨O₀,r₀,f₀,L,W,Ψ,ht,sol₀,cen₀,tr₀,pos₀,chart,fields₀,powpos,physical,
    chartBounds,bondi,inBound,higher⟩ := Basic V₀ hV₀.1 _ _ _ _ _ _ _ bg ε (cut (by simp [e,min_le_iff]))
  obtain ⟨eo,er,ef⟩ := firstStrip_mixedSolution_eq hΛ ht htw hD sol sol₀ cen cen₀
    (fun v hv => ⟨(tr v hv).1.trans (tr₀ v hv).1.symm,(tr v hv).2.trans (tr₀ v hv).2.symm⟩) pos₀
  have fields (p : ℝ × ℝ) (hp : p ∈ S) :
      W (p.1,pow p.2) = r p ∧ Ψ (p.1,pow p.2) = f p ∧
      L (p.1,pow p.2) = 2*m*|pow p.2|^(2*m-1)*O p :=
    ⟨(fields₀ p hp).1.trans (er (Or.inr hp)).symm,(fields₀ p hp).2.1.trans (ef (Or.inr hp)).symm,
      (fields₀ p hp).2.2.trans (congrArg (fun x => 2*m*|pow p.2|^(2*m-1)*x) (eo (Or.inr hp)).symm)⟩
  obtain ⟨energy,first,paired⟩ := firstStrip_frozenPrintedRows hn hΛ ha.2 hV₀.1 ⟨he.1,heA.2.trans_le cap₁⟩
    bg dom O r f L W Ψ eqS sub ud sol pos fields ana
  have partners := Partners a (cone (by simp [U,min_le_iff])) V₀ hV₀.1 _ _ _ _ _ _ _ bg ε
    (cut (by simp [e,min_le_iff])) O r f sol cen tr pos
  have incoming := In ε (cut (by simp [e,min_le_iff])) O r f sol cen tr pos (fun v hv =>
    ⟨(first (a,v) hv).1,(paired (a,v) hv).2.2.2.2.2.2.1,(paired (a,v) hv).2.2.2.2.2.2.2.1⟩)
  have up {Q x w : ℝ} (le : Q ≤ C) (hw : 0 ≤ w) (h : x ≤ Q*w) : x ≤ C*w :=
    h.trans (mul_le_mul_of_nonneg_right le hw)
  have down {w x : ℝ} (hw : 0 ≤ w) (h : B⁻¹*w ≤ x) : C⁻¹*w ≤ x :=
    (mul_le_mul_of_nonneg_right (inv_anti₀ hB (le_max_left B A)) hw).trans h
  have hBC : B ≤ C := le_max_left _ _
  have hAC : A ≤ C := le_max_right _ _
  have he0 := he.1.le
  have eγ : EqOn (lapseGamma D O r) (lapseGamma D O₀ r₀) D := fun p hp =>
    congrArg₂ (·/·) (eo hp) (Calc.partialV_congr er hp)
  have radial {g g₀ : ℝ × ℝ → ℝ} (eg : EqOn g g₀ D) : EqOn (bondiDr1 D r g) (bondiDr1 D r₀ g₀) D :=
    fun p hp => congrArg₂ (·/·) (Calc.partialV_congr eg hp) (Calc.partialV_congr er hp)
  refine ⟨O,r,f,L,W,Ψ,?_⟩
  intro H VC uc uCV
  refine ⟨ht,sol,cen,tr,pos,chart,fields,powpos,?_,?_,?_,?_,?_,?_,?_,partners,?_⟩
  · intro p hp
    dsimp only
    have hd : p ∈ D := Or.inr hp
    rw [eγ hd,Calc.partialV_congr er hd,er hd,Calc.partialU_congr er hd]
    obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈⟩ := physical p hp
    exact ⟨g₁,g₂,down (by positivity) g₃,up hBC (by positivity) g₄,down (by positivity) g₅,
      up hBC (by positivity) g₆,up hBC (by positivity) g₇,up hBC (by positivity) g₈⟩
  · intro p hp
    obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,a₁₁,a₁₂,a₁₃⟩ := chartBounds p hp
    exact ⟨down (by positivity) a₁,up hBC (by positivity) a₂,down (by positivity) a₃,
      up hBC (by positivity) a₄,down (by positivity) a₅,up hBC (by positivity) a₆,
      down (by positivity) a₇,up hBC (by positivity) a₈,up hBC (by positivity) a₉,
      up hBC (by positivity) a₁₀,up hBC (by positivity) a₁₁,up hBC (by positivity) a₁₂,
      up hBC (by positivity) a₁₃,firstStrip_frozenHigher_mono hB hBC higher p hp⟩
  · intro p hp
    have hd : p ∈ D := Or.inr hp
    have eb : lapseGammaBar D r p = lapseGammaBar D r₀ p :=
      congrArg ((-2:ℝ)*·) (Calc.partialU_congr er hd)
    rw [eb,Calc.partialU_congr ef hd]
    exact ⟨(bondi p hp).1.trans hBC,up hBC (by positivity) (bondi p hp).2⟩
  · intro v hv
    have hd : (a,v) ∈ D := Or.inr hv
    obtain ⟨q₀,q₁,q₂,q₃⟩ := inBound v hv
    have eq₂ : bondiDr2 D r f (a,v) = bondiDr2 D r₀ f₀ (a,v) := radial (radial ef) hd
    have eq₃ : bondiDr3 D r f (a,v) = bondiDr3 D r₀ f₀ (a,v) := radial (radial (radial ef)) hd
    rw [ef hd,radial ef hd,eq₂,eq₃]
    exact ⟨q₀.trans (le_max_left _ _),q₁.trans (le_max_left _ _),q₂.trans (le_max_left _ _),q₃.trans (le_max_left _ _)⟩
  · intro p hp
    obtain ⟨q1,q2,q3,q4⟩ := energy p hp
    exact ⟨up hAC (by positivity) q1,up hAC (by positivity) q2,up hAC (by positivity) q3,
      up hAC (by positivity) q4⟩
  · intro p hp
    obtain ⟨q1,q2,q3,q4,q5,q6⟩ := first p hp
    exact ⟨up hAC (by positivity) q1,up hAC (by positivity) q2,up hAC (by positivity) q3,
      up hAC (by positivity) q4,up hAC (by positivity) q5,up hAC (by positivity) q6⟩
  · intro p hp
    obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10⟩ := paired p hp
    exact ⟨up hAC (by positivity) q1,up hAC (by positivity) q2,up hAC (by positivity) q3,
      up hAC (by positivity) q4,up hAC (by positivity) q5,up hAC (by positivity) q6,
      up hAC (by positivity) q7,up hAC (by positivity) q8,up hAC (by positivity) q9,
      up hAC (by positivity) q10⟩
  · intro v v' hv hv' eq
    obtain ⟨q₀,q₁,q₂⟩ := incoming v v' hv hv' eq
    have grow := mul_le_mul_of_nonneg_right (le_max_right Bin K) he.1.le
    exact ⟨q₀.trans grow,q₁.trans grow,q₂.trans grow⟩

end CriticalCollapse.Cond
