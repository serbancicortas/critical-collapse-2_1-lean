module

public import CriticalCollapse.Proofs.Gcc258.BncSigmaStrip

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique CentreExt Bnc238 Bnc255

/-- Graph node BNC09-01S: for the
source compact family, Sigma obeys (a) the ball and radius bounds,
(b) the local and globally chained time-Lipschitz jet bounds, with
continuous strip fields, and (c) all radial/time and null top-jet bounds.
The source MG cutoff definition discharges epsilon_b <= 1; all strip
compatibility and continuity are proved from the local Sigma solutions. -/
theorem bnc0901S {c Λ εa εb ε uIn t₀ δ ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hc : 0 ≤ c) (hΛ : Λ < 0) (hε : ε ∈ Icc εa εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : |uIn| < 1) (hδ : 0 < δ) (ht₀ : uIn ≤ t₀)
    (htop : t₀+δ ≤ Elem.uEps ε/2)
    (hwidth : δ ≤ bncLeftWidth c Λ uIn εa εb) :
    let F := bncCentreDatum c ε
    let X := bncSigma Λ F t₀ δ
    let A2 := bncA2 c εa
    let A3 := bncA3 c εa
    let M := 4*(1+|Λ|+A2^2)
    let Kt := bncTimeConstant M*A3
    let L := bncLeftWidth c Λ uIn εa εb
    let hi := Elem.uEps ε
    let R := fun d : Fin 3 → Bool => bncStripJet hi L (fun a => (bncSigma Λ F a L).1) d
    let W := fun d : Fin 2 → Bool => bncStripJet hi L (fun a => (bncSigma Λ F a L).2.1) d
    let Φ := fun d : Fin 2 → Bool => bncStripJet hi L (fun a => (bncSigma Λ F a L).2.2) d
    (∀ p ∈ deltaJ t₀ δ, ∀ a b c : Bool,
      |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b
        (pd (deltaJ t₀ δ) c (fun q => X.1 q-q.1))) p| ≤ M) ∧
    (∀ p ∈ deltaJ t₀ δ, ∀ a b : Bool,
      |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b X.2.1) p| ≤ M) ∧
    (∀ p ∈ deltaJ t₀ δ, ∀ a b : Bool,
      |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b X.2.2) p| ≤ 1+A2) ∧
    (∀ p ∈ deltaJ t₀ δ, p.1/2 ≤ X.1 p) ∧
    (∀ ρ t s : ℝ, (ρ,t) ∈ deltaJ t₀ δ → (ρ,s) ∈ deltaJ t₀ δ →
      (∀ a b c : Bool,
        |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b (pd (deltaJ t₀ δ) c X.1)) (ρ,s)-
          pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b (pd (deltaJ t₀ δ) c X.1)) (ρ,t)| ≤ Kt*|s-t|) ∧
      (∀ a b : Bool,
        |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b X.2.1) (ρ,s)-
          pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b X.2.1) (ρ,t)| ≤ Kt*|s-t|) ∧
      (∀ a b : Bool,
        |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b X.2.2) (ρ,s)-
          pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b X.2.2) (ρ,t)| ≤ Kt*|s-t|)) ∧
    ((∀ d, ContinuousOn (R d) (bncStrip uIn hi L) ∧
      (∀ a, uIn ≤ a → a+L ≤ hi → EqOn (R d)
        ((List.ofFn d).foldr (fun j g => pd (deltaJ a L) j g) (bncSigma Λ F a L).1) (deltaJ a L)) ∧
      ∀ ρ ∈ Icc 0 (L/2), ∀ s ∈ Icc (uIn+ρ) (hi-ρ), ∀ t ∈ Icc (uIn+ρ) (hi-ρ),
        |R d (ρ,t)-R d (ρ,s)| ≤ Kt*|t-s|) ∧
    (∀ d, ContinuousOn (W d) (bncStrip uIn hi L) ∧
      (∀ a, uIn ≤ a → a+L ≤ hi → EqOn (W d)
        ((List.ofFn d).foldr (fun j g => pd (deltaJ a L) j g) (bncSigma Λ F a L).2.1) (deltaJ a L)) ∧
      ∀ ρ ∈ Icc 0 (L/2), ∀ s ∈ Icc (uIn+ρ) (hi-ρ), ∀ t ∈ Icc (uIn+ρ) (hi-ρ),
        |W d (ρ,t)-W d (ρ,s)| ≤ Kt*|t-s|) ∧
    (∀ d, ContinuousOn (Φ d) (bncStrip uIn hi L) ∧
      (∀ a, uIn ≤ a → a+L ≤ hi → EqOn (Φ d)
        ((List.ofFn d).foldr (fun j g => pd (deltaJ a L) j g) (bncSigma Λ F a L).2.2) (deltaJ a L)) ∧
      ∀ ρ ∈ Icc 0 (L/2), ∀ s ∈ Icc (uIn+ρ) (hi-ρ), ∀ t ∈ Icc (uIn+ρ) (hi-ρ),
        |Φ d (ρ,t)-Φ d (ρ,s)| ≤ Kt*|t-s|)) ∧
    (∀ p ∈ deltaJ t₀ δ,
      |partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.2.2)) p| ≤
        2*(Kt+bncRadialConstant M*(1+A2))) ∧
    (∀ p ∈ deltaJ t₀ δ,
      |partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.2.1)) p|+
      |partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ)
        (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.1))) p| ≤ 2*Kt+bncRadialConstant M) ∧
    (∀ p ∈ deltaJ t₀ δ, ∀ a b : Bool,
      |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b (partialV (deltaJ t₀ δ) X.2.2)) p| ≤ Kt) ∧
    (∀ p ∈ deltaJ t₀ δ, ∀ a b c : Bool,
      |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b (partialV (deltaJ t₀ δ) X.2.1)) p|+
      |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b
        (pd (deltaJ t₀ δ) c (partialV (deltaJ t₀ δ) X.1))) p| ≤ Kt) ∧
    ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ) ∧
    (∀ d : Fin 3 → Bool, ∀ p ∈ centreTriangle t₀ (t₀+δ),
      |((List.ofFn d).foldr (fun j g => pd (centreTriangle t₀ (t₀+δ)) j g)
        (toNullField X.2.2)) p| ≤ bncKL3 M A2 A3) ∧
    (∀ d : Fin 3 → Bool, ∀ p ∈ centreTriangle t₀ (t₀+δ),
      |((List.ofFn d).foldr (fun j g => pd (centreTriangle t₀ (t₀+δ)) j g)
        (toNullField X.2.1)) p| ≤ bncKL3 M A2 A3) ∧
    (∀ d : Fin 4 → Bool, ∀ p ∈ centreTriangle t₀ (t₀+δ),
      |((List.ofFn d).foldr (fun j g => pd (centreTriangle t₀ (t₀+δ)) j g)
        (toNullField X.1)) p| ≤ bncKL3 M A2 A3) := by
  have hcut := bnc0901S_compact_upper (hε.1.trans hε.2) hJ
  have hε0 : 0 < ε := hcut.1.trans_le hε.1
  have hεb0 : 0 < εb := hε0.trans_le hε.2
  obtain ⟨hFI,hn2I,hn3I⟩ := bnc0901S_datumBounds hc hε hJ huIn hδ ht₀ htop
  have hSI := bnc0901S_sigma_spec hΛ hδ (hwidth.trans (min_le_left _ _)) hFI hn2I
  obtain ⟨br,bw,bf,bl,lip,rad,met,tf,tm,cf,cw,cr⟩ :=
    bnc0901S_smallParameters hc hΛ hcut.1 hε hcut.2.le huIn hδ ht₀ htop hwidth hSI.1
  obtain ⟨nf,nw,nr⟩ := bnc0901S_null_smallParameters hc hΛ hcut.1 hε hcut.2.le
    huIn hδ ht₀ htop hwidth hSI.1
  let L := bncLeftWidth c Λ uIn εa εb
  have hL : 0 < L := hδ.trans_le hwidth
  have hu := Elem.bn01_strictAntiOn.antitoneOn hε0 hεb0 hε.2
  have hwide : L ≤ Elem.uEps ε-uIn :=
    (min_le_right _ _).trans (by linarith)
  have hdata (a : ℝ) (ha : uIn ≤ a) (hb : a+L ≤ Elem.uEps ε) :
      ContDiffOn ℝ 3 (bncCentreDatum c ε) (Icc a (a+L)) ∧
        fC2Norm a L (bncCentreDatum c ε) ≤ bncA2 c εa ∧
        fC3Norm a L (bncCentreDatum c ε) ≤ bncA3 c εa := by
    exact bnc0901S_datumBounds hc hε hJ huIn hL ha
      (by linarith [Elem.uEps_neg hε0])
  have hlo : uIn+L ≤ Elem.uEps ε := by linarith
  have hA2 : 0 ≤ bncA2 c εa :=
    (fC2Norm_nonneg uIn L (bncCentreDatum c ε)).trans (hdata uIn le_rfl hlo).2.1
  have hA3 : 0 ≤ bncA3 c εa :=
    (show 0 ≤ fC3Norm uIn L (bncCentreDatum c ε) from ENNReal.toReal_nonneg).trans
      (hdata uIn le_rfl hlo).2.2
  have HG := bnc0901S_sigmaStrip_uniformData hΛ hA2 hA3 hL hwide
    (min_le_left _ _) hdata
  exact ⟨br,bw,bf,bl,lip,HG,rad,met,tf,tm,cf,cw,cr,nf,nw,nr⟩

end CriticalCollapse.Gcc258
