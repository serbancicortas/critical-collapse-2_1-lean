module

public import CriticalCollapse.Proofs.Remainder.BootBoundaryData
public import CriticalCollapse.Proofs.Remainder.BootLapseTransport
public import CriticalCollapse.Proofs.Remainder.BootRadiusTransport
public import CriticalCollapse.Proofs.Remainder.BootScalarWeights
public import CriticalCollapse.Proofs.Remainder.BootScalarTransport
public import CriticalCollapse.Proofs.Remainder.BootstrapSupremum
public import CriticalCollapse.Proofs.Remainder.WeightedMaximum

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BOOT §3.4: dominate the transport coefficients by constants
independent of the attained maxima and the cone factor. -/
private theorem bootCoefficients {S E CD Λ σ X1 X2 X3 X4 : ℝ}
    (hS : 0 ≤ S) (hE : 0 ≤ E) (hCD : 0 ≤ CD) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hX1 : 0 ≤ X1) (hX2 : 0 ≤ X2) (hX3 : 0 ≤ X3) (hX4 : 0 ≤ X4) :
  let A := 1+|Λ| *S*(1+S)
  let T := S^2*A+2*S^4+S^2
  let Kω := 1+2*S*E+S+2*S^2+|Λ| *S
  let K4 := 1+|Λ| *S+|Λ| *S^2
  let K1 := 1+S*(S^2+T)
  let K2 := 1+T
  let AR := CD+X4
  let AU := CD+|Λ| *S*(CD+X4+S*X3)/2
  let C1 := S^2*X4+σ*(S^2*AU+2*S^4*AR+S^2*X2)
  let C2 := S^2*X4+σ*(S^2*AU+2*S^4*AR)+S^2*X1
  2*S*E+S*X1+S*X2+2*S^2+|Λ| *S*X3/2 ≤ Kω*(X1+X2+X3+1) ∧
  |Λ| *S/2*(σ*(CD+X4)+S*X3) ≤ K4*1*X3+K4*(CD+X4)*σ ∧
  S*(C1/2) ≤ K1*X4+K1*(CD+X2+X3+X4)*σ ∧
  C2/2 ≤ K2*(CD+X1+X3+X4) := by
  intro A T Kω K4 K1 K2 AR AU C1 C2
  have coeffL : 2*S*E+S*X1+S*X2+2*S^2+|Λ| *S*X3/2 ≤ Kω*(X1+X2+X3+1) := by
    dsimp [Kω]
    nlinarith only [show 0 ≤ 2*S*E by positivity, show 0 ≤ 2*S^2 by positivity,
      show 0 ≤ |Λ| *S by positivity, hS,
      mul_nonneg (show 0 ≤ 1+2*S*E+2*S^2+|Λ| *S by positivity) (add_nonneg hX1 hX2),
      mul_nonneg (show 0 ≤ 1+2*S*E+S+2*S^2+|Λ| *S/2 by positivity) hX3]
  have coeffR : |Λ| *S/2*(σ*(CD+X4)+S*X3) ≤ K4*1*X3+K4*(CD+X4)*σ := by
    dsimp [K4]
    nlinarith only [
      mul_nonneg (show 0 ≤ 1+|Λ| *S+|Λ| *S^2/2 by positivity) hX3,
      mul_nonneg (show 0 ≤ 1+|Λ| *S/2+|Λ| *S^2 by positivity)
        (mul_nonneg (add_nonneg hCD hX4) hσ)]
  have hAR : 0 ≤ AR := add_nonneg hCD hX4
  have hAU : 0 ≤ AU := by dsimp [AU]; positivity
  have hA : AU ≤ A*(CD+X3+X4) := by
    have H : CD+X4+S*X3 ≤ (1+S)*(CD+X3+X4) := by
      nlinarith only [hX3,mul_nonneg hS (add_nonneg hCD hX4)]
    have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ |Λ| *S/2 by positivity)
    have H'' := mul_nonneg (show 0 ≤ |Λ| *S*(1+S)/2 by positivity)
      (show 0 ≤ CD+X3+X4 by positivity)
    dsimp [AU,A]
    nlinarith only [H',H'',hX3,hX4]
  have forcing (Y : ℝ) (hY : 0 ≤ Y) :
      S^2*AU+2*S^4*AR+S^2*Y ≤ T*(CD+X3+X4+Y) := by
    have H1 := mul_le_mul_of_nonneg_left hA (sq_nonneg S)
    have H2 := mul_le_mul_of_nonneg_left
      (show AR ≤ CD+X3+X4+Y by dsimp [AR]; linarith only [hX3,hY])
      (show 0 ≤ 2*S^4 by positivity)
    have H3 := mul_le_mul_of_nonneg_left
      (show Y ≤ CD+X3+X4+Y by linarith only [hCD,hX3,hX4]) (sq_nonneg S)
    have H4 := mul_nonneg (show 0 ≤ S^2*A by dsimp [A]; positivity) hY
    dsimp [T]
    nlinarith only [H1,H2,H3,H4]
  have hT : 0 ≤ T := by dsimp [T,A]; positivity
  have coeff1 : S*(C1/2) ≤ K1*X4+K1*(CD+X2+X3+X4)*σ := by
    have H := mul_le_mul_of_nonneg_left (forcing X2 hX2) (show 0 ≤ S*σ/2 by positivity)
    have H4 := mul_nonneg (show 0 ≤ 1+S*(S^2/2+T) by positivity) hX4
    have Hs := mul_nonneg (show 0 ≤ 1+S*(S^2+T/2) by positivity)
      (show 0 ≤ (CD+X2+X3+X4)*σ by positivity)
    dsimp only [C1,K1]
    nlinarith only [H,H4,Hs]
  have coeff2 : C2/2 ≤ K2*(CD+X1+X3+X4) := by
    have H0 := mul_le_mul_of_nonneg_right hσ1 (show 0 ≤ S^2*AU+2*S^4*AR by positivity)
    have H : S^2*AU+2*S^4*AR ≤ T*(CD+X3+X4) := by
      simpa only [mul_zero,add_zero] using forcing 0 (by norm_num)
    have H1 := mul_nonneg (show 0 ≤ 1+(T-S^2/2) by dsimp [T,A]; nlinarith [show 0 ≤ S^2*A by dsimp [A]; positivity,show 0 ≤ S^4 by positivity,sq_nonneg S]) hX1
    have H2 := mul_nonneg (show 0 ≤ 1+T/2-S^2/2 by
      dsimp [T]
      have h : 0 ≤ S^2*A := by dsimp [A]; positivity
      linarith only [h,show 0 ≤ S^4 by positivity])
      (show 0 ≤ CD+X3+X4 by positivity)
    have H3 := mul_nonneg (show 0 ≤ S^2/2 by positivity) (add_nonneg hCD hX3)
    dsimp only [C2,K2]
    nlinarith only [H0,H,H1,H2,H3]
  exact ⟨coeffL,coeffR,coeff1,coeff2⟩

/-- EXT-BOOT §3.4: all four estimates after one application of
the transport equations, with their respective coefficients. -/
private theorem bootTransportEstimates {a b W ε q α η S E CD B0 Λ s X1 X2 X3 X4 : ℝ}
    (hab : a < b) (hb : b < 0) (ha : -1 ≤ a) (hW : W ∈ Ioc (0:ℝ) 1)
    (hε : ε ∈ Ioc (0:ℝ) 1) (hsmall : |b|^η ≤ E*ε)
    (hq : η ≤ q) (hq1 : q ≤ 1) (hη : 0 ≤ η) (hα : α ≤ 2)
    (hS : 0 < S) (hE : 0 ≤ E) (hCD : 0 ≤ CD)
    (hs : 0 ≤ s) (hsq : s ≤ q+1) (hs2 : s ≤ 2) (hsα : s ≤ 2-α)
    (hX1 : 0 ≤ X1) (hX2 : 0 ≤ X2) (hX3 : 0 ≤ X3) (hX4 : 0 ≤ X4)
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ} :
    let Q := Icc a b ×ˢ Icc 0 W
    IsDoubleNullSolution 2 Λ Q Ω r φ → IsDoubleNullSolution 2 Λ Q ΩE rE φE →
    (∀ p ∈ Q,
      Ω p ≤ S*|p.1|^q ∧ ΩE p ≤ S*|p.1|^q ∧
      |r p| ≤ S*|p.1| ∧ rE p ≤ S*|p.1| ∧ |p.1|/S ≤ r p ∧ |p.1|/S ≤ rE p ∧
      |partialU Q r p| ≤ S ∧ |partialU Q rE p| ≤ S ∧
      |partialV Q r p| ≤ S*|p.1|^(q+2) ∧ |partialV Q rE p| ≤ S*|p.1|^(q+2) ∧
      0 ≤ partialV Q rE p ∧
      |partialU Q φ p| ≤ S*|p.1|^(-1:ℝ) ∧ |partialU Q φE p| ≤ S*|p.1|^(-1:ℝ) ∧
      |partialV Q φ p| ≤ S*|p.1|^(q+1) ∧ |partialV Q φE p| ≤ S*|p.1|^(q+1) ∧
      |partialV Q (fun p => Real.log (Ω p)) p| ≤ S*|p.1|^(q+1) ∧
      |partialV Q (fun p => Real.log (ΩE p)) p| ≤ S*|p.1|^(q+1)) →
    rE (b,0) = r (b,0) →
    (∀ u ∈ Icc a b,
      |partialU Q φE (u,0)-(1-ε)*partialU Q φ (u,0)| ≤ CD*ε*|u|^(1-α-η) ∧
      |partialU Q rE (u,0)-partialU Q r (u,0)| ≤ CD*ε*|u|^(2-η) ∧
      |Real.log (ΩE (u,0))-Real.log (Ω (u,0))| ≤ B0*ε*|u|^(-η)) →
    (∀ p ∈ Q,
      |partialV Q φE p-(1-ε)*partialV Q φ p| ≤ X1*ε*|p.1|^(q+1-η) ∧
      |partialU Q φE p-(1-ε)*partialU Q φ p| ≤ X2*ε*|p.1|^(1-α-η) ∧
      |Real.log (ΩE p)-Real.log (Ω p)| ≤ X3*ε*|p.1|^(-η) ∧
      |partialV Q rE p-partialV Q r p| ≤ X4*ε*|p.1|^(q+2-η)) →
    let σ := |a|^s
    let AR := CD+X4
    let AU := CD+|Λ| *S*(CD+X4+S*X3)/2
    let C1 := S^2*X4+σ*(S^2*AU+2*S^4*AR+S^2*X2)
    let C2 := S^2*X4+σ*(S^2*AU+2*S^4*AR)+S^2*X1
    ∀ p ∈ Q,
      |partialV Q φE p-(1-ε)*partialV Q φ p| ≤ S*(2*S*E+C1/2)*ε*|p.1|^(q+1-η) ∧
      |partialU Q φE p-(1-ε)*partialU Q φ p| ≤ CD*ε*|p.1|^(1-α-η)+C2*ε*|p.1|^(q-η)*p.2/2 ∧
      |Real.log (ΩE p)-Real.log (Ω p)| ≤ (B0+(2*S*E+S*X1+S*X2+2*S^2+|Λ| *S*X3/2)*σ)*ε*|p.1|^(-η) ∧
      |partialV Q rE p-partialV Q r p| ≤ (2*S*E+|Λ| *S/2*(σ*(CD+X4)+S*X3))*ε*|p.1|^(q+2-η) := by
  intro Q h he hsize hcorner hzero hfirst σ AR AU C1 C2
  have he01 : ε ∈ Icc (0:ℝ) 1 := ⟨hε.1.le,hε.2⟩
  have hterminal := exterior_boot_terminal_data (β := q+1) hab hW he01 h he (by
    intro v hv
    obtain ⟨_,_,_,_,_,_,_,_,hr,hrE,_,_,_,hf,hfE,hl,hlE⟩ :=
      hsize (b,v) ⟨⟨hab.le,le_rfl⟩,hv⟩
    exact ⟨hf,hfE,by simpa only [show q+1+1 = q+2 by ring] using hr,
      by simpa only [show q+1+1 = q+2 by ring] using hrE,hl,hlE⟩)
  have hboundary := exterior_boot_radius_boundary hb ha hW.1 (by linarith only [hq,hq1])
    hq1 hε.1.le hCD h he hcorner (fun u hu => (hzero u hu).2.1)
  have HL := exterior_boot_lapse_transport hab hb ha hW (sub_nonneg.mpr hq) hα hη he01
    hS.le hE (show 0 ≤ 2*S by positivity) hX1 hX2 hX3 hs hsq h he hsmall
    (fun p hp => by
      obtain ⟨ho,hoe,_,_,_,_,_,_,_,_,_,hf,hfe,hv,_,_,_⟩ := hsize p hp
      exact ⟨ho,hoe,hf,hfe,hv⟩)
    (fun p hp => ⟨(hfirst p hp).1,(hfirst p hp).2.1,(hfirst p hp).2.2.1⟩)
    (fun v hv => (hterminal v hv).2.2) (fun u hu => (hzero u hu).2.2)
  have HR := exterior_boot_radius_transport hab hb ha hW (by linarith only [hq]) hε.1.le hS.le
    hE (show 0 ≤ 2*S by positivity) hCD hX3 hX4 hs hsq h he hsmall
    (fun p hp => ⟨(hsize p hp).1,(hsize p hp).2.1,(hsize p hp).2.2.1⟩)
    (fun p hp => ⟨(hfirst p hp).2.2.1,(hfirst p hp).2.2.2⟩)
    (fun u hu => (hboundary u hu).2)
    (fun v hv => by simpa only [show q+1+1 = q+2 by ring] using (hterminal v hv).2.1)
  have HF := exterior_boot_scalar_weights hab hb ha hW (by linarith only [hq,hη]) hq1
    (by linarith only [hq,hq1]) he01 hS hCD hX3 hX4 hs hsq hs2 hsα h he
    (fun p hp => by
      obtain ⟨ho,hoe,hr,_,hl,hle,hu,hue,hv,hve,_,hf,_,hfv,_,_,_⟩ := hsize p hp
      exact ⟨ho,hoe,hr,hl,hle,hu,hue,hv,hve,hf,hfv⟩)
    hfirst hcorner (fun u hu => (hzero u hu).2.1)
  have hC1 : 0 ≤ C1 := by dsimp [C1,AU,AR]; positivity
  have hC2 : 0 ≤ C2 := by dsimp [C2,AU,AR]; positivity
  have HS := exterior_boot_scalar_transports hab hb hW.1 (by linarith only [hq]) hε.1.le hS
    hE (show 0 ≤ 2*S by positivity) hC1 h he hsmall
    (fun p hp => by
      obtain ⟨_,_,_,hr,hl,hle,_,_,_,_,hv,_,_,_,_,_,_⟩ := hsize p hp
      exact ⟨hl,hle,hr,hv⟩)
    HF (fun v hv => (hterminal v hv).1) (fun u hu => (hzero u hu).1)
  intro p hp
  exact ⟨(HS p hp).1,(HS p hp).2,HL p hp,(HR p hp).2⟩

/-- EXT-BOOT, EXTE-CLOSE §§3.1–3.5: uniform analytical closure on the
closed common rectangle. The constants are chosen from the size and
incoming edge coefficients before the cone, width, perturbation and
fields. The terminal edge bounds, all source estimates and the finite
weighted maximum argument are proved inside the lemma. -/
theorem exterior_boot_rectangle
    (q α η S E CD B0 Λ : ℝ)
    (hq : η ≤ q) (hq1 : q ≤ 1) (hη : 0 < η)
    (hα : α < 2) (hqa : 1 < q+α)
    (hS : 0 < S) (hE : 0 < E) (hCD : 0 < CD) (hB0 : 0 < B0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ M > 0,
    ∀ {a b W ε : ℝ}, a < b → b < 0 → |a| ≤ U → W ∈ Ioc (0:ℝ) 1 →
    ε ∈ Ioc (0:ℝ) 1 → |b|^η ≤ E*ε →
    ∀ {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ},
    let Q := Icc a b ×ˢ Icc 0 W
    IsDoubleNullSolution 2 Λ Q Ω r φ → IsDoubleNullSolution 2 Λ Q ΩE rE φE →
    (∀ p ∈ Q,
      Ω p ≤ S*|p.1|^q ∧ ΩE p ≤ S*|p.1|^q ∧
      |r p| ≤ S*|p.1| ∧ rE p ≤ S*|p.1| ∧ |p.1|/S ≤ r p ∧ |p.1|/S ≤ rE p ∧
      |partialU Q r p| ≤ S ∧ |partialU Q rE p| ≤ S ∧
      |partialV Q r p| ≤ S*|p.1|^(q+2) ∧ |partialV Q rE p| ≤ S*|p.1|^(q+2) ∧
      0 ≤ partialV Q rE p ∧
      |partialU Q φ p| ≤ S*|p.1|^(-1:ℝ) ∧ |partialU Q φE p| ≤ S*|p.1|^(-1:ℝ) ∧
      |partialV Q φ p| ≤ S*|p.1|^(q+1) ∧ |partialV Q φE p| ≤ S*|p.1|^(q+1) ∧
      |partialV Q (fun p => Real.log (Ω p)) p| ≤ S*|p.1|^(q+1) ∧
      |partialV Q (fun p => Real.log (ΩE p)) p| ≤ S*|p.1|^(q+1)) →
    rE (b,0) = r (b,0) →
    (∀ u ∈ Icc a b,
      |partialU Q φE (u,0)-(1-ε)*partialU Q φ (u,0)| ≤ CD*ε*|u|^(1-α-η) ∧
      |partialU Q rE (u,0)-partialU Q r (u,0)| ≤ CD*ε*|u|^(2-η) ∧
      |Real.log (ΩE (u,0))-Real.log (Ω (u,0))| ≤ B0*ε*|u|^(-η)) →
    ∀ p ∈ Q,
      |partialV Q φE p-(1-ε)*partialV Q φ p| ≤ M*ε*|p.1|^(q+1-η) ∧
      |partialU Q φE p-(1-ε)*partialU Q φ p| ≤ M*ε*|p.1|^(1-α-η) ∧
      |Real.log (ΩE p)-Real.log (Ω p)| ≤ M*ε*|p.1|^(-η) ∧
      |partialV Q rE p-partialV Q r p| ≤ M*ε*|p.1|^(q+2-η) := by
  let s := min (2-α) (min (q+α-1) (min (q+1) 2))
  have hs : 0 < s := lt_min (by linarith only [hα]) (lt_min (by linarith only [hqa])
    (lt_min (by linarith only [hq,hη]) (by norm_num)))
  have hsα : s ≤ 2-α := min_le_left _ _
  have hsa : s ≤ q+α-1 := (min_le_right _ _).trans (min_le_left _ _)
  have hsq : s ≤ q+1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs2 : s ≤ 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let A := 1+|Λ| *S*(1+S)
  let T := S^2*A+2*S^4+S^2
  let Kω := 1+2*S*E+S+2*S^2+|Λ| *S
  let K4 := 1+|Λ| *S+|Λ| *S^2
  let K1 := 1+S*(S^2+T)
  let K2 := 1+T
  obtain ⟨U,hU,hU1,hM1,hM2,hM3,hM4,hclose⟩ :=
    exterior_supremum_closure (2*S*E) B0 (2*S*E) CD S 1 Kω K4 K1 K2 s
      (by positivity) hB0 (by positivity) hCD hS (by norm_num)
      (by dsimp [Kω]; positivity) (by dsimp [K4]; positivity)
      (by dsimp [K1,T,A]; positivity) (by dsimp [K2,T,A]; positivity) hs
  let M1 := 4*(S*(2*S*E)+K1*(4*(2*S*E+K4*1*(4*B0))))
  let M2 := 4*CD
  let M3 := 4*B0
  let M4 := 4*(2*S*E+K4*1*(4*B0))
  refine ⟨U,hU,hU1,M1+M2+M3+M4,by linarith only [hM1,hM2,hM3,hM4],?_⟩
  intro a b W ε hab hb haU hW hε hsmall Ω r φ ΩE rE φE Q h he hsize hcorner hzero
  have ha : -1 ≤ a := by linarith only [neg_abs_le a,haU,hU1]
  let F : Fin 4 → ℝ × ℝ → ℝ := ![
    fun p => partialV Q φE p-(1-ε)*partialV Q φ p,
    fun p => partialU Q φE p-(1-ε)*partialU Q φ p,
    fun p => Real.log (ΩE p)-Real.log (Ω p),
    fun p => partialV Q rE p-partialV Q r p]
  let e : Fin 4 → ℝ := ![q+1-η,1-α-η,-η,q+2-η]
  have hF : ∀ i, ContinuousOn (F i) Q := by
    intro i
    fin_cases i
    · exact (Calc.contDiffOn_partialV he.2.1 he.2.2.2.2.1).continuousOn.sub
        (continuousOn_const.mul (Calc.contDiffOn_partialV h.2.1 h.2.2.2.2.1).continuousOn)
    · exact (Calc.contDiffOn_partialU he.2.1 he.2.2.2.2.1).continuousOn.sub
        (continuousOn_const.mul (Calc.contDiffOn_partialU h.2.1 h.2.2.2.2.1).continuousOn)
    · exact (he.2.2.1.continuousOn.log (fun p hp => (he.2.2.2.2.2.1 p hp).ne')).sub
        (h.2.2.1.continuousOn.log (fun p hp => (h.2.2.2.2.2.1 p hp).ne'))
    · exact (Calc.contDiffOn_partialV he.2.1 he.2.2.2.1).continuousOn.sub
        (Calc.contDiffOn_partialV h.2.1 h.2.2.2.1).continuousOn
  obtain ⟨X,hX⟩ := exterior_weighted_maxima hab hb hW.1 hε.1 F e hF
  let X1 := X 0
  let X2 := X 1
  let X3 := X 2
  let X4 := X 3
  have hX1 : 0 ≤ X1 := (hX 0).1
  have hX2 : 0 ≤ X2 := (hX 1).1
  have hX3 : 0 ≤ X3 := (hX 2).1
  have hX4 : 0 ≤ X4 := (hX 3).1
  have atMaximum (i : Fin 4) (C : ℝ)
      (H : ∀ p ∈ Q, |F i p| ≤ C*ε*|p.1|^(e i)) : X i ≤ C := by
    obtain ⟨p,hp,hh⟩ := (hX i).2.2
    rw [hh,div_le_iff₀ (mul_pos hε.1 (Real.rpow_pos_of_pos
      (abs_pos.mpr (hp.1.2.trans_lt hb).ne) _))]
    exact (H p hp).trans_eq (by ring)
  have hfirst (p : ℝ × ℝ) (hp : p ∈ Q) :
      |F 0 p| ≤ X1*ε*|p.1|^(q+1-η) ∧ |F 1 p| ≤ X2*ε*|p.1|^(1-α-η) ∧
      |F 2 p| ≤ X3*ε*|p.1|^(-η) ∧ |F 3 p| ≤ X4*ε*|p.1|^(q+2-η) :=
    ⟨(hX 0).2.1 p hp,(hX 1).2.1 p hp,(hX 2).2.1 p hp,(hX 3).2.1 p hp⟩
  have HT := bootTransportEstimates hab hb ha hW hε hsmall hq hq1 hη.le hα.le
    hS hE.le hCD.le hs.le hsq hs2 hsα hX1 hX2 hX3 hX4 h he hsize hcorner hzero hfirst
  let σ := |a|^s
  let AR := CD+X4
  let AU := CD+|Λ| *S*(CD+X4+S*X3)/2
  let C1 := S^2*X4+σ*(S^2*AU+2*S^4*AR+S^2*X2)
  let C2 := S^2*X4+σ*(S^2*AU+2*S^4*AR)+S^2*X1
  have hσ : 0 ≤ σ := Real.rpow_nonneg (abs_nonneg _) _
  have hσ1 : σ ≤ 1 := Real.rpow_le_one (abs_nonneg _) (haU.trans hU1) hs.le
  have hC2 : 0 ≤ C2 := by dsimp [C2,AU,AR]; positivity
  have X3bound : X3 ≤ B0+(2*S*E+S*X1+S*X2+2*S^2+|Λ| *S*X3/2)*σ :=
    atMaximum 2 _ (fun p hp => (HT p hp).2.2.1)
  have X4bound : X4 ≤ 2*S*E+|Λ| *S/2*(σ*(CD+X4)+S*X3) :=
    atMaximum 3 _ (fun p hp => (HT p hp).2.2.2)
  have X1bound : X1 ≤ S*(2*S*E+C1/2) := atMaximum 0 _ (fun p hp => (HT p hp).1)
  have X2bound : X2 ≤ CD+C2*σ/2 := atMaximum 1 _ (by
    intro p hp
    change |F 1 p| ≤ (CD+C2*σ/2)*ε*|p.1|^(1-α-η)
    have H := exterior_cone_power hp.1.1 (hp.1.2.trans_lt hb) ha hs.le hsa (η := α+η-1)
    have hpw : |p.1|^(q-η) ≤ σ*|p.1|^(1-α-η) := by
      simpa only [show q+α-1-(α+η-1) = q-η by ring,
        show -(α+η-1) = 1-α-η by ring] using H
    calc
      _ ≤ CD*ε*|p.1|^(1-α-η)+C2*ε*|p.1|^(q-η)*p.2/2 := (HT p hp).2.1
      _ ≤ CD*ε*|p.1|^(1-α-η)+C2*ε*(σ*|p.1|^(1-α-η))*1/2 := by
        have H1 := mul_le_mul_of_nonneg_left hpw (mul_nonneg hC2 hε.1.le)
        have H2 := mul_le_mul H1 (hp.2.2.trans hW.2) hp.2.1
          (mul_nonneg (mul_nonneg hC2 hε.1.le) (mul_nonneg hσ (Real.rpow_nonneg (abs_nonneg _) _)))
        exact add_le_add le_rfl (div_le_div_of_nonneg_right H2 (by norm_num : 0 ≤ (2:ℝ)))
      _ = _ := by ring)
  obtain ⟨coeffL,coeffR,coeff1,coeff2⟩ := bootCoefficients (Λ := Λ) (σ := σ)
    hS.le hE.le hCD.le hσ hσ1 hX1 hX2 hX3 hX4
  have ha0 : a < 0 := hab.trans hb
  obtain ⟨b1,b2,b3,b4⟩ := hclose |a| (abs_pos.mpr ha0.ne) haU X1 X2 X3 X4
    (X3bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right coeffL hσ)))
    (X4bound.trans (by
      change |Λ| *S/2*(σ*(CD+X4)+S*X3) ≤ K4*1*X3+K4*(CD+X4)*σ at coeffR
      change 2*S*E+|Λ| *S/2*(σ*(CD+X4)+S*X3) ≤ 2*S*E+K4*1*X3+K4*(CD+X4)*σ
      linarith only [coeffR]))
    (X1bound.trans (by
      change S*(C1/2) ≤ K1*X4+K1*(CD+X2+X3+X4)*σ at coeff1
      change S*(2*S*E+C1/2) ≤ S*(2*S*E)+K1*X4+K1*(CD+X2+X3+X4)*σ
      nlinarith only [coeff1]))
    (X2bound.trans (by
      change C2/2 ≤ K2*(CD+X1+X3+X4) at coeff2
      change CD+C2*σ/2 ≤ CD+K2*(CD+X1+X3+X4)*σ
      nlinarith only [mul_le_mul_of_nonneg_right coeff2 hσ]))
  intro p hp
  have grow (x : ℝ) {m : ℝ} (H : x ≤ m/2) (hm : 0 ≤ m) (hm' : m ≤ M1+M2+M3+M4)
      (z : ℝ) : x*ε*|p.1|^z ≤ (M1+M2+M3+M4)*ε*|p.1|^z :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (H.trans ((by linarith only [hm] : m/2 ≤ m).trans hm')) hε.1.le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  exact ⟨(hfirst p hp).1.trans (grow X1 b1 hM1.le (by linarith only [hM2,hM3,hM4]) _),
    (hfirst p hp).2.1.trans (grow X2 b2 hM2.le (by linarith only [hM1,hM3,hM4]) _),
    (hfirst p hp).2.2.1.trans (grow X3 b3 hM3.le (by linarith only [hM1,hM2,hM4]) _),
    (hfirst p hp).2.2.2.trans (grow X4 b4 hM4.le (by linarith only [hM1,hM2,hM3]) _)⟩

end CriticalCollapse.Remainder
