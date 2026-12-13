module

public import CriticalCollapse.Proofs.RrChainB.JetLinearity
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.ThirdCalculus
public import CriticalCollapse.Proofs.GarfEight.Chart

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set DoubleNull

/-- Linear within-domain outgoing jets used in the source lapse cancellation
at arXiv v1 L.1866--1810, for every order available from classical regularity. -/
theorem outgoingJet_linear {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {f g : ℝ × ℝ → ℝ} {k : ℕ} (hf : ContDiffOn ℝ k f D)
    (hg : ContDiffOn ℝ k g D) (a : ℝ) {p : ℝ × ℝ} (hp : p ∈ D) :
    (partialV D)^[k] (fun q => f q+a*g q) p =
      (partialV D)^[k] f p+a*(partialV D)^[k] g p := by
  have H := RrChainB.mixedJet_sub_constMul hD k hf hg (-a) 0 k (by omega) p hp
  simpa only [Function.iterate_zero_apply,neg_mul,sub_neg_eq_add] using H

/-- The u-only normalization in arXiv v1 L.1776 contributes no outgoing
jet on the closed actual carrier. -/
theorem outgoingJet_normalization {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hneg : ∀ p ∈ D, p.1 < 0)
    (a b : ℝ) {k : ℕ} (hk : 0 < k) {p : ℝ × ℝ} (hp : p ∈ D) :
    (partialV D)^[k] (fun q => a+b*Real.log (-q.1)) p = 0 := by
  have he : EqOn (partialV D (fun q => a+b*Real.log (-q.1))) (fun _ => 0) D := by
    intro q hq
    have H := ((hasFDerivAt_fst (𝕜:=ℝ) (E:=ℝ) (F:=ℝ) (p:=q)).neg.log
      (neg_ne_zero.mpr (hneg q hq).ne)).const_mul b
    have HH := (hasFDerivAt_const a q).add H
    change HasFDerivAt (fun z : ℝ × ℝ => a+b*Real.log (-z.1)) _ q at HH
    rw [partialV_eq_of_hasFDerivWithinAt HH.hasFDerivWithinAt (hD q hq)]
    simp
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have H := RrChainB.iterate_partialV_congr he j hp
  have hz : (partialV D)^[j] (fun _ : ℝ × ℝ => (0:ℝ)) = fun _ => 0 := by
    clear hk H
    induction j with
    | zero => rfl
    | succ j hj => rw [Function.iterate_succ_apply',hj]; funext q; simp [partialV]
  simpa only [Function.iterate_succ_apply,hz] using H

/-- The combined lapse/scalar source jet at arXiv v1 L.1866--1810 is exactly
the pulled-back Region I error. The Garfinkle terms cancel BEFORE taking
any estimate, with derivatives at fixed u on the actual within-domain carrier. -/
theorem combinedTrace_jet {D P : Set (ℝ × ℝ)} {n : ℕ} {c : ℝ}
    (hn : 1 ≤ n) (hc : c^2 = (2*(n:ℝ)-1)/(2*n))
    (hD : UniqueDiffOn ℝ D) (hP : UniqueDiffOn ℝ P)
    (hD0 : D ⊆ GarfExact.D0)
    (hneg : ∀ p ∈ P, p.1 < 0 ∧ p.2 < 0)
    (hmap : MapsTo (Eiib299.chartW n) P D)
    {Ω φ : ℝ × ℝ → ℝ} (hΩ : ContDiffOn ℝ 3 Ω D)
    (hφ : ContDiffOn ℝ 3 φ D) (hpos : ∀ p ∈ D, 0 < Ω p)
    {p : ℝ × ℝ} (hp : p ∈ P) :
    let E := fun q => (Real.log (Ω q)-Real.log (garfinkleOmega2 c q))+
      2*c*(φ q-garfinklePhi c q)
    let O := fun q : ℝ × ℝ => (2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n q)
    let Φ := fun q => φ (Eiib299.chartW n q)
    (partialV P)^[3] (fun q => Real.log (O q)+2*c*Φ q) p =
      (partialV P)^[3] (fun q => E (Eiib299.chartW n q)) p := by
  intro E O Φ
  have hlog := hΩ.log (fun q hq => (hpos q hq).ne')
  have hG := GarfExact.garfExact_solution c 3 (by norm_num)
  have hGl : ContDiffOn ℝ 3 (fun q => Real.log (garfinkleOmega2 c q)) D := by
    apply ((hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne')).mono hD0).congr
    intro q hq
    rw [GarfProv.lapse_eq c (hD0 hq)]
  have hGp : ContDiffOn ℝ 3 (garfinklePhi c) D := by
    apply (hG.2.2.2.2.1.mono hD0).congr
    intro q hq
    exact GarfProv.phi_eq c (hD0 hq)
  have hE : ContDiffOn ℝ 3 E D := (hlog.sub hGl).add (contDiffOn_const.mul (hφ.sub hGp))
  have hW : ContDiffOn ℝ 3 (Eiib299.chartW n) P := by
    apply (contDiffOn_fst.prodMk ((contDiffOn_snd.neg.pow (2*n)).neg)).congr
    intro q hq
    simp only [Eiib299.chartW,abs_of_neg (hneg q hq).2]
  have hEC : ContDiffOn ℝ 3 (fun q => E (Eiib299.chartW n q)) P := hE.comp hW hmap
  let G := fun q : ℝ × ℝ => Real.log (2*(n:ℝ))-c^2*Real.log (-q.1)
  have hGnorm : ContDiffOn ℝ 3 G P := contDiffOn_const.sub
    (contDiffOn_const.mul (contDiffOn_fst.neg.log (fun q hq => neg_ne_zero.mpr (hneg q hq).1.ne)))
  have he : EqOn (fun q => Real.log (O q)+2*c*Φ q)
      (fun q => E (Eiib299.chartW n q)+G q) P := by
    intro q hq
    have hraw := hD0 (hmap hq)
    have hcn : 2*(n:ℝ)*c^2=2*(n:ℝ)-1 := by
      have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [hc]; field_simp
    have hcancel := (GarfEight.garfEight_cancellation_negative c
      (show (Eiib299.chartW n q).1 < 0 from (hneg q hq).1) hraw.2).2
    dsimp [E,O,Φ,G]
    rw [← (RiiOwnerB.canonical_chart_weight hn hc (hneg q hq).2).1]
    change Real.log (2*(n:ℝ)*|(Eiib299.chartW n q).2|^(c^2)*Ω (Eiib299.chartW n q))+2*c*φ (Eiib299.chartW n q) = _
    rw [Real.log_mul (mul_ne_zero (by positivity : 2*(n:ℝ) ≠ 0)
        (Real.rpow_pos_of_pos (abs_pos.mpr hraw.2.ne) _).ne') (hpos _ (hmap hq)).ne',
      Real.log_mul (by positivity : 2*(n:ℝ) ≠ 0)
        (Real.rpow_pos_of_pos (abs_pos.mpr hraw.2.ne) _).ne',
      Real.log_rpow (abs_pos.mpr hraw.2.ne),abs_of_neg hraw.2,
      GarfProv.lapse_eq c hraw,GarfProv.phi_eq c hraw]
    simp only [GarfExact.lapse,Real.log_exp]
    rw [show (Eiib299.chartW n q).1=q.1 from rfl] at hcancel
    linear_combination hcancel
  rw [RrChainB.iterate_partialV_congr he 3 hp]
  have H := outgoingJet_normalization hP (fun q hq => (hneg q hq).1)
    (Real.log (2*(n:ℝ))) (-c^2) (by norm_num : 0 < (3:ℕ)) hp
  have HG : (partialV P)^[3] G p=0 := by simpa only [G,neg_mul,sub_eq_add_neg] using H
  simpa only [HG,one_mul,add_zero] using (outgoingJet_linear hP hEC hGnorm 1 hp)

end CriticalCollapse.B0ChainARecovery.Prio3
