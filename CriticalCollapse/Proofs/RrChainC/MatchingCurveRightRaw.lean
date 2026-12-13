module

public import CriticalCollapse.Proofs.RrChainB.CurvePhysicalChartJets
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.RrChainC

open Filter Set RrChainB
open scoped Topology

/-- RR-F1-T2 (RR-F1-DOWNSTREAM, T2). The physical power-chain jets
along a moving outgoing fibre extend continuously from the right,
including when the outgoing interval collapses at the seam. The limit
uses the physical within-domain derivatives at the seam point. -/
theorem rrF1T2_rightRawTrace {G : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {S : Set ℝ} {s a b m : ℝ} {g : ℝ → ℝ} (hs : s ∈ S)
    (hG : UniqueDiffOn ℝ G) (hf : ContDiffOn ℝ 3 f G) (hm : 0 < m)
    (hb : b < 0) (hgs : g s = a) (hg : ContinuousOn g S)
    (hcurve : ∀ u ∈ S, g u ∈ Icc a b ∧ (u,g u) ∈ G)
    (hFibre : ∀ u ∈ S, ∀ v ∈ Icc a (g u), (u,v) ∈ G) :
    let V := fun u => -|g u|^(1/(2*m))
    let J := fun u => Icc (V s) (V u)
    let R := fun u t => f (u,outgoingPowerInverse m t)
    let p := (s,a)
    let W := -V s
    let j₁ := 2*m*W^(2*m-1)
    let j₂ := -(2*m)*(2*m-1)*W^(2*m-2)
    let j₃ := 2*m*(2*m-1)*(2*m-2)*W^(2*m-3)
    let d₁ := partialV G f p
    let d₂ := partialV G (partialV G f) p
    let d₃ := partialV G (partialV G (partialV G f)) p
    let l := 𝓝[S ∩ g ⁻¹' Ioi a] s
    Tendsto (fun u => derivWithin (R u) (J u) (V u)) l (𝓝 (j₁*d₁)) ∧
    Tendsto (fun u => iteratedDerivWithin 2 (R u) (J u) (V u)) l
      (𝓝 (j₂*d₁+j₁^2*d₂)) ∧
    Tendsto (fun u => iteratedDerivWithin 3 (R u) (J u) (V u)) l
      (𝓝 (j₃*d₁+3*j₁*j₂*d₂+j₁^3*d₃)) := by
  intro V J R p W j₁ j₂ j₃ d₁ d₂ d₃ l
  let P := fun u => (u,g u)
  have hP : ContinuousOn P S := continuous_id.continuousOn.prodMk hg
  have hMap : MapsTo P S G := fun u hu => (hcurve u hu).2
  have hV : ContinuousOn V S := ((hg.abs.rpow_const fun _ _ => Or.inr (by positivity))).neg
  have hW u : -V u = |g u|^(1/(2*m)) := neg_neg _
  have hW₀ : ContinuousOn (fun u => -V u) S := hV.neg
  have hWpos u (hu : u ∈ S) : 0 < -V u := by
    rw [hW]
    exact Real.rpow_pos_of_pos (abs_pos.mpr ((hcurve u hu).1.2.trans_lt hb).ne) _
  have pow (q : ℝ) : ContinuousWithinAt (fun u => (-V u)^q) (S ∩ g ⁻¹' Ioi a) s :=
    (hW₀.rpow_const (fun u hu => Or.inl (hWpos u hu).ne') s hs).mono inter_subset_left
  have h₁ := (pow (2*m-1)).const_mul (2*m)
  have h₂ := (pow (2*m-2)).const_mul (-(2*m)*(2*m-1))
  have h₃ := (pow (2*m-3)).const_mul (2*m*(2*m-1)*(2*m-2))
  have jets (j : ℕ) (hj : j ≤ 3) :
      ContinuousWithinAt (fun u => ((partialV G)^[j] f) (P u)) (S ∩ g ⁻¹' Ioi a) s := by
    have hj' : (0 : WithTop ℕ∞) + j ≤ 3 := by simpa using (show (j : WithTop ℕ∞) ≤ 3 by exact_mod_cast hj)
    exact (((Calc.contDiffOn_iterate_partialV hG j 0 (hf.of_le hj')).continuousOn.comp hP hMap)
      s hs).mono inter_subset_left
  have d (u : ℝ) (hu : u ∈ S ∩ g ⁻¹' Ioi a) :=
    rr64A_physicalChartJets (show a < g u from hu.2) ((hcurve u hu.1).1.2.trans_lt hb)
      hm hG hf (hFibre u hu.1)
  have raw (u : ℝ) (hu : u ∈ S ∩ g ⁻¹' Ioi a) :
      let b₁ := ((partialV G)^[1] f) (P u)
      let b₂ := ((partialV G)^[2] f) (P u)
      let b₃ := ((partialV G)^[3] f) (P u)
      let c₁ := 2*m*(-V u)^(2*m-1)
      let c₂ := -(2*m)*(2*m-1)*(-V u)^(2*m-2)
      let c₃ := 2*m*(2*m-1)*(2*m-2)*(-V u)^(2*m-3)
      derivWithin (R u) (J u) (V u) = c₁*b₁ ∧
      iteratedDerivWithin 2 (R u) (J u) (V u) = c₂*b₁+c₁^2*b₂ ∧
      iteratedDerivWithin 3 (R u) (J u) (V u) = c₃*b₁+3*c₁*c₂*b₂+c₁^3*b₃ := by
    obtain ⟨hLt,_,hd⟩ := d u hu
    have hInv : outgoingPowerInverse m (V u) = g u :=
      rrF1ChDef_powerInverse_left hm ((hcurve u hu.1).1.2.trans_lt hb)
    have he := hd (V u) ⟨hLt.le,le_rfl⟩
    have hJ : V s = -|a|^(1/(2*m)) := by rw [show V s = -|g s|^(1/(2*m)) from rfl,hgs]
    simpa only [J,hJ,hInv,P,Function.iterate_succ_apply',Function.iterate_zero,id_eq] using he
  have ha : ∀ᶠ u in l, u ∈ S ∩ g ⁻¹' Ioi a := self_mem_nhdsWithin
  have hP₀ : P s = p := congrArg (fun x => (s,x)) hgs
  have hd₁ := jets 1 (by decide)
  have hd₂ := jets 2 (by decide)
  have hd₃ := jets 3 (by decide)
  have t₁ := (h₁.mul hd₁).tendsto.congr' (ha.mono fun u hu => (raw u hu).1.symm)
  have t₂ := ((h₂.mul hd₁).add ((h₁.pow 2).mul hd₂)).tendsto.congr'
    (ha.mono fun u hu => (raw u hu).2.1.symm)
  have t₃ := (((h₃.mul hd₁).add (((h₁.const_mul 3).mul h₂).mul hd₂)).add
    ((h₁.pow 3).mul hd₃)).tendsto.congr' (ha.mono fun u hu => (raw u hu).2.2.symm)
  simpa only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,hP₀,Function.iterate_succ_apply',Function.iterate_zero,id_eq,W,j₁,j₂,j₃,d₁,d₂,d₃] using
    And.intro t₁ (And.intro t₂ t₃)

end CriticalCollapse.RrChainC
