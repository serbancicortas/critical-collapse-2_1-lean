module

public import CriticalCollapse.Proofs.EpsChainB.RealIncomingResidual
public import CriticalCollapse.Proofs.Prio12.FirstStripFubini

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.3 row 9: the residual term in the exact order of the
incoming energy identity. Curved Fubini uses the same closed strip
and the inverse of its matching curve. -/
theorem realFirstStrip_incomingResidualBulk {n m uIn uE K Kmax C δ : ℝ}
    (hn : 4 ≤ n) (hml : n-0.02 ≤ m) (hmn : m ≤ n)
    (huIn : -1 ≤ uIn) (huE : uE < 0)
    (hK : 0 < K) (hKmax : K ≤ Kmax) (hC : 0 ≤ C) {F e : ℝ × ℝ → ℝ} :
    let a := RiiEps.squareParameter m
    let α := RiiEps.alphaParameter m
    let β := 2-α
    let VC := fun t : ℝ => -(K*|t|^β)
    let s := fun W : ℝ => -(|W|/K)^(1/β)
    let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uE ∧ VC p.1 ≤ p.2 ∧ p.2 ≤ VC uE}
    ContinuousOn F D → ContinuousOn e D →
    (∀ p ∈ D, |p.1| * |p.2|^(4*m-2) * F p^2 ≤
      C*(|p.1|^(2-2*α)*|p.2|^(2*m-2)+|p.1|^(2*a+1))) →
    ∀ u V : ℝ, (u,V) ∈ D →
    (∀ W ∈ Icc (VC u) V, (∫ t in u..s W, |t|^a*e (t,W)^2) ≤ |u|^δ) →
    (∫ t in u..s V, ∫ W in VC t..V, |t|^a * |W|^(2*m-1) * |F (t,W)*e (t,W)|) ≤
      (Real.sqrt (8*C)*(max 1 Kmax)^(2*n)+Real.sqrt C*(max 1 Kmax)^(2*n)) *
        |u|^(δ/2+a+2-α) := by
  intro a α β VC s D hF he hbound u V hp henergy
  have hm := RiiEps.real_parameter_lower hn hml
  have hm0 : 0 < m := by linarith
  have hβid : 2*m*β = a+2 := (RiiEps.real_parameter_identities hm0).2.1
  have hβ : 0 < β := by
    by_contra! hc
    have hb := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*m by positivity) hc
    have h := (RiiEps.real_bulk_ranges hm).1
    change (437/500:ℝ) ≤ a at h
    linarith
  have hu0 : u < 0 := hp.2.1.trans_lt huE
  have hV0 : V < 0 := hp.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huE.ne) β)))
  have hW₀ : VC u = -(K*(-u)^β) := by dsimp [VC]; rw [abs_of_neg hu0]
  have hsm (W : ℝ) (hW : W ∈ Icc (VC u) V) :
      s W ∈ Icc u uE ∧ VC (s W) = W := by
    have hp' : (u,W) ∈ D := ⟨hp.1,hp.2.1,hW.1,hW.2.trans hp.2.2.2⟩
    obtain ⟨t,⟨ht,heq⟩,_⟩ := realFirstStrip_matchingPoint huE hK hβ hp'
    have h := Prio12.strip2B_realFirstStripMatchingTime hK hβ (ht.2.trans_lt huE) heq
    change s W = t at h
    rw [h]
    exact ⟨ht,heq⟩
  have hh (W : ℝ) (hW : W ∈ Icc (VC u) V) :
      MapsTo (fun t => (t,W)) (Icc u (s W)) D := by
    have hp' : (u,W) ∈ D := ⟨hp.1,hp.2.1,hW.1,hW.2.trans hp.2.2.2⟩
    exact (realFirstStrip_horizontal huE hK hβ hp' (hsm W hW).1 (hsm W hW).2).2
  have hV := (hsm V ⟨hp.2.2.1,le_rfl⟩).1
  let J := fun p : ℝ × ℝ => |p.1|^a * |p.2|^(2*m-1) * |F p*e p|
  have hcont : ContinuousOn J D :=
    ((continuousOn_fst.abs.rpow_const (fun p hp' => Or.inl
      (abs_ne_zero.mpr (hp'.2.1.trans_lt huE).ne))).mul
        (continuousOn_snd.abs.rpow_const (fun p hp' => Or.inl (abs_ne_zero.mpr
          (hp'.2.2.2.trans_lt (neg_neg_of_pos
            (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huE.ne) β)))).ne))))
      |>.mul (hF.mul he).abs
  have hsub : {p : ℝ × ℝ | p.1 ∈ Icc u (s V) ∧ VC p.1 ≤ p.2 ∧ p.2 ≤ V} ⊆ D := by
    intro p hp'
    exact ⟨hp.1.trans hp'.1.1,hp'.1.2.trans hV.2,hp'.2.1,hp'.2.2.trans hp.2.2.2⟩
  have hswap := (Prio12.strip2B_realFirstStripFubini huE hK hβ (p := (u,V)) hp
    (hcont.mono hsub)).2.2.1
  have h := realFirstStrip_incomingResidualIntegral
    (s := s) (F := F) (e := e) (δ := δ) hn hml hmn hu0 (huIn.trans hp.1) hV0 hK hKmax hC
    (by rw [← hW₀]; exact hp.2.2.1)
    (by
      rw [← hW₀]
      intro W hW
      obtain ⟨hs,hs'⟩ := hsm W hW
      have hs0 := hs.2.trans_lt huE
      exact ⟨hs.1,hs0,by simpa only [VC,abs_of_neg hs0] using hs'⟩)
    (by rw [← hW₀]; exact fun W hW =>
      hF.comp (continuousOn_id.prodMk continuousOn_const) (hh W hW))
    (by rw [← hW₀]; exact fun W hW =>
      he.comp (continuousOn_id.prodMk continuousOn_const) (hh W hW))
    (by
      rw [← hW₀]
      intro W hW t ht
      have h := hbound (t,W) (hh W hW ht)
      simpa only [abs_of_neg (ht.2.trans_lt ((hsm W hW).1.2.trans_lt huE)),
        abs_of_neg (hW.2.trans_lt hV0)] using h)
    (by
      rw [← hW₀]
      intro W hW
      calc
        _ = ∫ t in u..s W, |t|^a*e (t,W)^2 := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le (hsm W hW).1.1] at ht
          dsimp only
          rw [abs_of_neg (ht.2.trans_lt ((hsm W hW).1.2.trans_lt huE))]
        _ ≤ _ := by simpa only [abs_of_neg hu0] using henergy W hW)
  rw [← hW₀,← abs_of_neg hu0] at h
  refine hswap.trans_le ((le_of_eq ?_).trans h)
  apply intervalIntegral.integral_congr
  intro W hW
  rw [uIcc_of_le hp.2.2.1] at hW
  change (∫ t in u..s W, J (t,W)) =
    (-W)^(2*m-1)*(∫ t in u..s W, (-t)^a*|F (t,W)*e (t,W)|)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (hsm W hW).1.1] at ht
  dsimp [J]
  rw [abs_of_neg (hW.2.trans_lt hV0),abs_of_neg (ht.2.trans_lt ((hsm W hW).1.2.trans_lt huE))]
  ring

end CriticalCollapse.EpsChainB
