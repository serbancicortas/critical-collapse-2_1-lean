module

public import CriticalCollapse.Proofs.Ri211.PowerFlux
public import CriticalCollapse.Proofs.Ri211.LogFlux
public import CriticalCollapse.Proofs.Ri211.KernelAlgebra

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory CentreExt

/-- Graph node RIA-ES: combine the three full
Schwarz integrals into the exact source coefficient C0*(20*K^(1/2-d)+8*L_K).
This analysis lemma takes the pointwise forcing majorant proved by
riaEs_source_forcing, after replacing the monotone radius by its endpoint. -/
theorem riaEs_forcing_integral {u v K R d M C : ℝ} (huv : u ≤ v) (hv : v < 0)
    (hK : 0 < K) (hR : 0 ≤ R) (hRU : R ≤ |u|) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hd : 3/4 ≤ d) (hd1 : d < 1) (hU1 : |u| ≤ 1) (hgap : v-u ≤ 4*R)
    (hbound : K*|u|^(d+2) ≤ |v|) {a b II : ℝ × ℝ → ℝ}
    (ha : ContinuousOn a (centreTriangle u v)) (hb : ContinuousOn b (centreTriangle u v))
    (hII : ContinuousOn II (centreTriangle u v)) :
    let δ := (1-d)*(3+2*d)/2
    let W := R*|u|^(2*δ)
    let L := Real.sqrt (max 0 (Real.log (1/K)))+Real.sqrt (16/(7*Real.exp 1))
    (∀ t ∈ Icc u v, (∫ s in u..t, (a (s,t))^2) ≤ M*W) →
    (∀ s ∈ Icc u v, (∫ t in s..v, (b (s,t))^2) ≤ M*W) →
    (∀ p ∈ centreTriangle u v,
      |II p| ≤ 4*C*R*(|p.1|^(d-1/2)*|p.2|^(-d-1/2)*|a p|)+
        2*C*R*(|p.1|^(d-1)*|p.2|^(-d)*|b p|)+2*C*(Real.sqrt (|p.1|/|p.2|)*|b p|)) →
    (∫ s in u..v, ∫ t in s..v, |II (s,t)|) ≤ C*(20*K^(1/2-d)+8*L)*Real.sqrt M*W := by
  intro δ W L hfa hfb hmajor
  let f₁ := fun p : ℝ × ℝ => |p.1|^(d-1/2)*|p.2|^(-d-1/2)*|a p|
  let f₂ := fun p : ℝ × ℝ => |p.1|^(d-1)*|p.2|^(-d)*|b p|
  let f₃ := fun p : ℝ × ℝ => Real.sqrt (|p.1|/|p.2|)*|b p|
  have huNe : ∀ p ∈ centreTriangle u v, |p.1| ≠ 0 := fun p hp =>
    (abs_pos.mpr ((hp.2.1.trans hp.2.2).trans_lt hv).ne).ne'
  have hvNe : ∀ p ∈ centreTriangle u v, |p.2| ≠ 0 := fun p hp =>
    (abs_pos.mpr (hp.2.2.trans_lt hv).ne).ne'
  have hpowU (e : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1|^e) (centreTriangle u v) :=
    continuous_fst.abs.continuousOn.rpow_const (fun p hp => Or.inl (huNe p hp))
  have hpowV (e : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.2|^e) (centreTriangle u v) :=
    continuous_snd.abs.continuousOn.rpow_const (fun p hp => Or.inl (hvNe p hp))
  have h₁ : ContinuousOn f₁ (centreTriangle u v) := ((hpowU _).mul (hpowV _)).mul ha.abs
  have h₂ : ContinuousOn f₂ (centreTriangle u v) := ((hpowU _).mul (hpowV _)).mul hb.abs
  have h₃ : ContinuousOn f₃ (centreTriangle u v) :=
    (continuous_fst.abs.continuousOn.div continuous_snd.abs.continuousOn hvNe).sqrt.mul hb.abs
  have hc₁ : ContinuousOn (fun p => (4*C*R)*f₁ p) (centreTriangle u v) := continuousOn_const.mul h₁
  have hc₂ : ContinuousOn (fun p => (2*C*R)*f₂ p) (centreTriangle u v) := continuousOn_const.mul h₂
  have hc₃ : ContinuousOn (fun p => (2*C)*f₃ p) (centreTriangle u v) := continuousOn_const.mul h₃
  have hi := riaEs_triangle_mono huv hII.abs ((hc₁.add hc₂).add hc₃) hmajor
  have he : (∫ s in u..v, ∫ t in s..v, ((4*C*R)*f₁ (s,t)+(2*C*R)*f₂ (s,t)+(2*C)*f₃ (s,t))) =
      (4*C*R)*(∫ s in u..v, ∫ t in s..v, f₁ (s,t))+
      (2*C*R)*(∫ s in u..v, ∫ t in s..v, f₂ (s,t))+
      (2*C)*(∫ s in u..v, ∫ t in s..v, f₃ (s,t)) := by
    calc
      _ = (∫ s in u..v, ∫ t in s..v,
              (4*C*R)*f₁ (s,t)+(2*C*R)*f₂ (s,t))+
            (∫ s in u..v, ∫ t in s..v, (2*C)*f₃ (s,t)) :=
        riaEs_triangle_add huv (hc₁.add hc₂) hc₃
      _ = (∫ s in u..v, ∫ t in s..v, (4*C*R)*f₁ (s,t))+
            (∫ s in u..v, ∫ t in s..v, (2*C*R)*f₂ (s,t))+
            (∫ s in u..v, ∫ t in s..v, (2*C)*f₃ (s,t)) := by
        rw [riaEs_triangle_add huv hc₁ hc₂]
      _ = _ := by rw [riaEs_triangle_const_mul,riaEs_triangle_const_mul,
          riaEs_triangle_const_mul]
  simp only [Pi.add_apply] at hi
  rw [he] at hi
  have hIn := riaEs_incoming_power_flux huv hv hK hR hRU hd hM hbound ha hfa
  have hOut := riaEs_outgoing_power_flux huv hv hK hR hRU hd hM hbound hb hfb
  have hLog := riaEs_w2_integral huv hv hK hU1 hR hRU hM hgap hd1.le
    (riaEs_exponent_margins hd hd1).2.1 hbound hb hfb
  have h₁b := mul_le_mul_of_nonneg_left hIn (show 0 ≤ 4*C by positivity)
  have h₂b := mul_le_mul_of_nonneg_left hOut (show 0 ≤ 2*C by positivity)
  have h₃b := mul_le_mul_of_nonneg_left hLog (show 0 ≤ 2*C by positivity)
  dsimp only [f₁,f₂,f₃] at hi
  nlinarith only [hi,h₁b,h₂b,h₃b]

end CriticalCollapse.Ri211
