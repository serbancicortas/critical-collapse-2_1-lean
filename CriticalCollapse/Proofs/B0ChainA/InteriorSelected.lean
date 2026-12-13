module

public import CriticalCollapse.Proofs.B0in286.B0In31
public import CriticalCollapse.Proofs.B0ChainA.H1Producer
public import CriticalCollapse.Proofs.B0ChainA.Hyp51FromIn41
public import CriticalCollapse.Proofs.B0ChainA.ConsumedIn41

@[expose] public section
namespace CriticalCollapse.B0ChainA
open Set Filter Topology B0 B0x287 B0.Hyp51 Elem
open scoped ContDiff

/-- Graph node B0-PAR, cutoff helper (BRANCH-ZERO L.8-20): the
parameter-only cutoff supplies P1 and |uIn| <= 1 before selecting a cone. -/
theorem b0_source_cutoff (n : ℕ) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ uIn : ℝ, |uIn| ≤ U →
      b0K n Λ * |uIn|^(b0c n^2+1) < 1 := by
  let w := b0c n^2+1
  let T := (1/(2*b0K n Λ))^(1/w)
  have hK : 0 < b0K n Λ := b0K_pos n hΛ
  have hw : 0 < w := by dsimp [w]; positivity
  have hb : 0 < 1/(2*b0K n Λ) := by positivity
  have hT : 0 < T := Real.rpow_pos_of_pos hb _
  have heq : T^w = 1/(2*b0K n Λ) := by
    dsimp only [T]
    simpa only [one_div] using Real.rpow_inv_rpow hb.le hw.ne'
  refine ⟨min 1 T,lt_min zero_lt_one hT,min_le_left _ _,?_⟩
  intro uIn hu
  have hp := Real.rpow_le_rpow (abs_nonneg uIn) (hu.trans (min_le_right _ _)) hw.le
  rw [heq] at hp
  have hm := mul_le_mul_of_nonneg_left hp hK.le
  have he : b0K n Λ * (1/(2*b0K n Λ)) = 1/2 := by field_simp
  rw [he] at hm
  exact hm.trans_lt (by norm_num)

/-- Graph node B0-HYP51#h1-threshold (BRANCH-ZERO L.114-144,L.197-296,L.393-398):
instantiate the landed IN31 producer and derive P1 from a parameter-only
cutoff. The ENTIRE named IN41 conclusion remains, with every unused clause.
No IN31, matching, raw estimate or cutoff proof-step hypothesis is exposed. -/
theorem b0Hyp51H1_of_in41 (n : ℕ) (hn : 4 ≤ n)
    (Λ C_I : ℝ) (hΛ : Λ < 0) (hC : 0 < C_I) :
    ∃ U > 0, ∃ Cφ > 0,
    ∀ (uIn : ℝ) (huIn : uIn < 0), |uIn| ≤ U →
    ∃ ΩI rI φI : ℝ × ℝ → ℝ,
    ( let RI := B0.regionI n Λ uIn;
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI ΩI rI φI) ∧
      ContDiffOn ℝ ∞ ΩI RI ∧ ContDiffOn ℝ ∞ rI RI ∧ ContDiffOn ℝ ∞ φI RI ∧
      HasCenterData RI (phiCenterLog (b0c n)) ΩI rI φI ∧
      (∀ t ∈ Ico uIn 0, (t,t) ∈ RI) ∧
      (∀ p ∈ RI, p.1 = p.2 → partialU RI rI p = -(1/2) ∧
        hawkingMass Λ RI ΩI rI p = 0)) ∧
    ∀ ΩII rII φII ΩV rV φV : ℝ × ℝ → ℝ,
    ∀ (hB0In41 : let RI := B0.regionI n Λ uIn;
      let R := B0.regionII n Λ uIn;
      let RV := toUV n '' R;
      let q := b0c n ^ 2;
      let N : ℝ := n;
      let l : ℝ × ℝ → ℝ := fun p => Real.log (ΩV p);
      let dU := partialU RV;
      let dV := partialV RV;
      let uC : ℝ → ℝ := fun V => uCurve (b0c n) Λ (-|V| ^ (2 * n));
      let X1 : Fin 3 → ℝ × ℝ → ℝ := ![φI,fun p => Real.log (ΩI p),rI];
      let X2 : Fin 3 → ℝ × ℝ → ℝ := ![φII,fun p => Real.log (ΩII p),rII];
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (rI (uCurve (b0c n) Λ v,v)) *
          partialV RI φI (uCurve (b0c n) Λ v,v) /
          partialV RI rI (uCurve (b0c n) Λ v,v);
      let φC : ℝ → ℝ := fun u => φI (u,b0vC n Λ u);
      let φa := phiA (b0c n) Λ θC φC;
      let ψ : ℝ × ℝ → ℝ := fun p => φV p - φa (p.1,-|p.2|^(2*n));
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R ΩII rII φII) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RV ΩV rV φV) ∧
      (∀ p ∈ R,
        ΩV (toUV n p) = 2*N* |b0Vchart n p.2|^(2*N-1)*ΩII p ∧
        rV (toUV n p) = rII p ∧ φV (toUV n p) = φII p) ∧
      (∀ i, ∀ u ∈ Ico uIn 0,
        X1 i (u,b0vC n Λ u) = X2 i (u,b0vC n Λ u) ∧
        partialU RI (X1 i) (u,b0vC n Λ u) = partialU R (X2 i) (u,b0vC n Λ u) ∧
        partialV RI (X1 i) (u,b0vC n Λ u) = partialV R (X2 i) (u,b0vC n Λ u)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        Reg41Ext RV (coneC0minus uIn) (reg41PureVWord RV j φV) ∧
        Reg41Ext RV (coneC0minus uIn) (reg41PureVWord RV j l)) ∧
      (∀ p ∈ RV,
        C_I⁻¹* |p.1| ≤ rV p ∧ rV p ≤ C_I* |p.1| ∧
        C_I⁻¹*(|p.1|^(q+2)+|p.2|^(2*N-1)) ≤ dV rV p ∧
        dV rV p ≤ C_I*(|p.1|^(q+2)+|p.2|^(2*N-1)) ∧
        C_I⁻¹* |p.1|^q ≤ ΩV p ∧ ΩV p ≤ C_I* |p.1|^q ∧
        |dU φV p-b0c n/(|p.1|)| ≤ C_I* |p.1|^(1-b0alpha n) ∧
        |dU l p| ≤ C_I* |p.1|^(-1 : ℝ) ∧
        |rV p - -p.1/2| ≤ C_I* |p.1|^(q+2) ∧
        |dU rV p+1/2| ≤ C_I* |p.1|^2 ∧
        |dU (dU rV) p| ≤ C_I* |p.1| ∧
        |dU (dU (dV rV)) p| ≤ C_I* |p.1|^q ∧
        |dV φV p| ≤ C_I * (|p.2| ^ (N-1) * |p.1| ^ (-(1/2) : ℝ) + |p.1| ^ (q+1)) ∧
        |dU (dV φV) p| ≤ C_I * (|p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ) + |p.1| ^ q) ∧
        |dV l p| ≤ C_I * (|p.1| ^ (q+1) + |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dV (dV rV) p| ≤ C_I * (|p.1| ^ (2*q+3) +
          |p.1| ^ (q+2) * |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-2)) ∧
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ C_I * (|p.2| ^ (N-2) + |p.1| ^ (2*q+5/2)) ∧
        |dU (dV (dV φV)) p| ≤ C_I * (|p.1| ^ (-(3/2) : ℝ) * |p.2| ^ (N-2) + |p.1| ^ (2*q+1)) ∧
        |dU (dV l) p| ≤ C_I * (|p.1| ^ q + |p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ)) ∧
        |dV (dV l) p| ≤ C_I * (|p.1| ^ (2*q+2) + |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dU (dV (dV rV)) p| ≤ C_I * (|p.1| ^ (2*q+2) +
          |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+1)) ∧
        |dV (dV (dV rV)) p| ≤ C_I * (|p.1| ^ (3*q+4) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-3)) ∧
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤ C_I * (|p.1| ^ (3*q+7/2) + |p.2| ^ (N-3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+3/2)) ∧
        |dV (dV (dV l)) p| ≤ C_I * (|p.1| ^ (3*q+3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3) * |p.1| ^ (-(1/2) : ℝ)) ∧
        |dV (dV (dV (dV rV))) p| ≤ C_I * (|p.1| ^ (4*q+5) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3))) ∧
      (∀ p ∈ R,
        |partialV R rII p - dvRA (b0c n) Λ p| ≤
          C_I*(|dvRA (b0c n) Λ p| * |p.1|^(2-b0alpha n))) ∧
      (∀ p ∈ R,
        |φa p-(-b0c n*Real.log (-p.1)+2*b0c n*Real.log 2)| ≤
          C_I* |p.1|^(2-b0alpha n)) ∧
      EqOn φa φII (B0.curveC n Λ uIn) ∧
      (∀ p ∈ RV,
        let E := regionIIRect n (b0c n) Λ uIn p.1 p.2;
        let ψV := partialV E ψ;
        (∫ W in b0VC n Λ p.1..p.2, ψV (p.1,W)^2) +
          (∫ u in p.1..uC p.2, ∫ W in b0VC n Λ u..p.2,
            |u|⁻¹*ψV (u,W)^2) ≤
          |p.1|^(2+(4*N-1)/(8*N^2)))),
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      EqOn Ω ΩV (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn r rV (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn φ φV (toUV n '' B0.regionII n Λ uIn) ∧
      IsDoubleNullSolution 3 Λ
        (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) Ω r φ ∧
      B0.Hyp51.ConeInputs n Λ uIn r (fun p => Real.log (Ω p)) φ ∧
      (let D := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
       let q := b0c n ^ 2
       let l : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
       let dU := partialU D
       let dV := partialV D
       ∀ u ∈ Ico uIn 0,
      C_I⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ C_I*|u| ∧
      C_I⁻¹*|u|^(b0c n^2) ≤ Ω (u,0) ∧ Ω (u,0) ≤ C_I*|u|^(b0c n^2) ∧
      |partialU D φ (u,0) - b0c n/(|u|)| ≤ C_I*|u|^(1-b0alpha n) ∧
      |partialU D (fun p => Real.log (Ω p)) (u,0)| ≤ C_I*|u|^(-1 : ℝ) ∧
      |r (u,0) - -u/2| ≤ C_I*|u|^(b0c n^2+2) ∧
      |partialU D r (u,0)+1/2| ≤ C_I*|u|^2 ∧
      |partialU D (partialU D r) (u,0)| ≤ C_I*|u| ∧
      |dV φ (u,0)| ≤ C_I * |u| ^ (q+1) ∧
      |dU (dV φ) (u,0)| ≤ C_I * |u| ^ q ∧
      |dV l (u,0)| ≤ C_I * |u| ^ (q+1) ∧
      |dV (dV r) (u,0)| ≤ C_I * |u| ^ (2*q+3) ∧
      |Real.sqrt (r (u,0)) * dV (dV φ) (u,0)| ≤ C_I * |u| ^ (2*q+5/2) ∧
      |dU (dV (dV φ)) (u,0)| ≤ C_I * |u| ^ (2*q+1) ∧
      |dU (dV l) (u,0)| ≤ C_I * |u| ^ q ∧
      |dV (dV l) (u,0)| ≤ C_I * |u| ^ (2*q+2) ∧
      |dU (dV (dV r)) (u,0)| ≤ C_I * |u| ^ (2*q+2) ∧
      |dV (dV (dV r)) (u,0)| ≤ C_I * |u| ^ (3*q+4) ∧
      |Real.sqrt (r (u,0)) * dV (dV (dV φ)) (u,0)| ≤ C_I * |u| ^ (3*q+7/2) ∧
      |dV (dV (dV l)) (u,0)| ≤ C_I * |u| ^ (3*q+3) ∧
      |dV (dV (dV (dV r))) (u,0)| ≤ C_I * |u| ^ (4*q+5) ∧
      |partialV D r (u,0) - kappaLN n (b0c n) Λ/2*|u|^(q+2)| ≤
        C_I*(|kappaLN n (b0c n) Λ/2*|u|^(q+2)| * |u|^(2-b0alpha n)) ∧
      |u|/2 ≤ r (u,0)) ∧
      (∀ u ∈ Ico uIn 0,
        |φ (u,0)+b0c n*Real.log (-u)| ≤ Cφ ∧
        (|uIn| ≤ Real.exp (-2*Cφ/b0c n) →
          b0c n/2*|Real.log (-u)| ≤ |φ (u,0)| ∧
          |φ (u,0)| ≤ 3*b0c n/2*|Real.log (-u)|)) := by
  obtain ⟨Cφ,hCφ,hNode⟩ := b0Hyp51H1_from_full_predecessors n hn Λ C_I hΛ hC
  obtain ⟨UP,hUP,hUP1,hP⟩ := b0_source_cutoff n Λ hΛ
  obtain ⟨U3,hU3,hSource⟩ := B0in286.b0In31 n hn Λ hΛ
  refine ⟨min UP (U3),lt_min hUP (hU3),Cφ,hCφ,?_⟩
  intro uIn huIn hu
  have huP : |uIn| ≤ UP := hu.trans (min_le_left _ _)
  have hu3s : |uIn| ≤ U3 := hu.trans (min_le_right _ _)
  have hu3 : uIn ∈ Ico (-U3) 0 := by
    refine ⟨?_,huIn⟩
    rw [abs_of_neg huIn] at hu3s
    linarith
  obtain ⟨ΩI,rI,φI,hB0In31⟩ := hSource uIn hu3
  refine ⟨ΩI,rI,φI,hB0In31,?_⟩
  intro ΩII rII φII ΩV rV φV hB0In41
  exact hNode uIn huIn (huP.trans hUP1) (hP uIn huP) ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41

/-- Graph node B0-HYP51 (BRANCH-ZERO L.114-144,L.197-296,L.393-398):
instantiate the landed IN31 producer and derive P1 from a parameter-only
cutoff. The ENTIRE named IN41 conclusion remains, with every unused clause.
No IN31, matching, raw estimate or cutoff proof-step hypothesis is exposed. -/
theorem b0Hyp51_of_in41 (n : ℕ) (hn : 4 ≤ n)
    (Λ C_I : ℝ) (hΛ : Λ < 0) (hC : 0 < C_I) :
    ∃ U > 0, ∃ CH > 0,
    ∀ (uIn : ℝ) (huIn : uIn < 0), |uIn| ≤ U →
    ∃ ΩI rI φI : ℝ × ℝ → ℝ,
    ( let RI := B0.regionI n Λ uIn;
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI ΩI rI φI) ∧
      ContDiffOn ℝ ∞ ΩI RI ∧ ContDiffOn ℝ ∞ rI RI ∧ ContDiffOn ℝ ∞ φI RI ∧
      HasCenterData RI (phiCenterLog (b0c n)) ΩI rI φI ∧
      (∀ t ∈ Ico uIn 0, (t,t) ∈ RI) ∧
      (∀ p ∈ RI, p.1 = p.2 → partialU RI rI p = -(1/2) ∧
        hawkingMass Λ RI ΩI rI p = 0)) ∧
    ∀ ΩII rII φII ΩV rV φV : ℝ × ℝ → ℝ,
    ∀ (hB0In41 : let RI := B0.regionI n Λ uIn;
      let R := B0.regionII n Λ uIn;
      let RV := toUV n '' R;
      let q := b0c n ^ 2;
      let N : ℝ := n;
      let l : ℝ × ℝ → ℝ := fun p => Real.log (ΩV p);
      let dU := partialU RV;
      let dV := partialV RV;
      let uC : ℝ → ℝ := fun V => uCurve (b0c n) Λ (-|V| ^ (2 * n));
      let X1 : Fin 3 → ℝ × ℝ → ℝ := ![φI,fun p => Real.log (ΩI p),rI];
      let X2 : Fin 3 → ℝ × ℝ → ℝ := ![φII,fun p => Real.log (ΩII p),rII];
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (rI (uCurve (b0c n) Λ v,v)) *
          partialV RI φI (uCurve (b0c n) Λ v,v) /
          partialV RI rI (uCurve (b0c n) Λ v,v);
      let φC : ℝ → ℝ := fun u => φI (u,b0vC n Λ u);
      let φa := phiA (b0c n) Λ θC φC;
      let ψ : ℝ × ℝ → ℝ := fun p => φV p - φa (p.1,-|p.2|^(2*n));
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R ΩII rII φII) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RV ΩV rV φV) ∧
      (∀ p ∈ R,
        ΩV (toUV n p) = 2*N* |b0Vchart n p.2|^(2*N-1)*ΩII p ∧
        rV (toUV n p) = rII p ∧ φV (toUV n p) = φII p) ∧
      (∀ i, ∀ u ∈ Ico uIn 0,
        X1 i (u,b0vC n Λ u) = X2 i (u,b0vC n Λ u) ∧
        partialU RI (X1 i) (u,b0vC n Λ u) = partialU R (X2 i) (u,b0vC n Λ u) ∧
        partialV RI (X1 i) (u,b0vC n Λ u) = partialV R (X2 i) (u,b0vC n Λ u)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        Reg41Ext RV (coneC0minus uIn) (reg41PureVWord RV j φV) ∧
        Reg41Ext RV (coneC0minus uIn) (reg41PureVWord RV j l)) ∧
      (∀ p ∈ RV,
        C_I⁻¹* |p.1| ≤ rV p ∧ rV p ≤ C_I* |p.1| ∧
        C_I⁻¹*(|p.1|^(q+2)+|p.2|^(2*N-1)) ≤ dV rV p ∧
        dV rV p ≤ C_I*(|p.1|^(q+2)+|p.2|^(2*N-1)) ∧
        C_I⁻¹* |p.1|^q ≤ ΩV p ∧ ΩV p ≤ C_I* |p.1|^q ∧
        |dU φV p-b0c n/(|p.1|)| ≤ C_I* |p.1|^(1-b0alpha n) ∧
        |dU l p| ≤ C_I* |p.1|^(-1 : ℝ) ∧
        |rV p - -p.1/2| ≤ C_I* |p.1|^(q+2) ∧
        |dU rV p+1/2| ≤ C_I* |p.1|^2 ∧
        |dU (dU rV) p| ≤ C_I* |p.1| ∧
        |dU (dU (dV rV)) p| ≤ C_I* |p.1|^q ∧
        |dV φV p| ≤ C_I * (|p.2| ^ (N-1) * |p.1| ^ (-(1/2) : ℝ) + |p.1| ^ (q+1)) ∧
        |dU (dV φV) p| ≤ C_I * (|p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ) + |p.1| ^ q) ∧
        |dV l p| ≤ C_I * (|p.1| ^ (q+1) + |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dV (dV rV) p| ≤ C_I * (|p.1| ^ (2*q+3) +
          |p.1| ^ (q+2) * |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-2)) ∧
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ C_I * (|p.2| ^ (N-2) + |p.1| ^ (2*q+5/2)) ∧
        |dU (dV (dV φV)) p| ≤ C_I * (|p.1| ^ (-(3/2) : ℝ) * |p.2| ^ (N-2) + |p.1| ^ (2*q+1)) ∧
        |dU (dV l) p| ≤ C_I * (|p.1| ^ q + |p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ)) ∧
        |dV (dV l) p| ≤ C_I * (|p.1| ^ (2*q+2) + |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dU (dV (dV rV)) p| ≤ C_I * (|p.1| ^ (2*q+2) +
          |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+1)) ∧
        |dV (dV (dV rV)) p| ≤ C_I * (|p.1| ^ (3*q+4) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-3)) ∧
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤ C_I * (|p.1| ^ (3*q+7/2) + |p.2| ^ (N-3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+3/2)) ∧
        |dV (dV (dV l)) p| ≤ C_I * (|p.1| ^ (3*q+3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3) * |p.1| ^ (-(1/2) : ℝ)) ∧
        |dV (dV (dV (dV rV))) p| ≤ C_I * (|p.1| ^ (4*q+5) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3))) ∧
      (∀ p ∈ R,
        |partialV R rII p - dvRA (b0c n) Λ p| ≤
          C_I*(|dvRA (b0c n) Λ p| * |p.1|^(2-b0alpha n))) ∧
      (∀ p ∈ R,
        |φa p-(-b0c n*Real.log (-p.1)+2*b0c n*Real.log 2)| ≤
          C_I* |p.1|^(2-b0alpha n)) ∧
      EqOn φa φII (B0.curveC n Λ uIn) ∧
      (∀ p ∈ RV,
        let E := regionIIRect n (b0c n) Λ uIn p.1 p.2;
        let ψV := partialV E ψ;
        (∫ W in b0VC n Λ p.1..p.2, ψV (p.1,W)^2) +
          (∫ u in p.1..uC p.2, ∫ W in b0VC n Λ u..p.2,
            |u|⁻¹*ψV (u,W)^2) ≤
          |p.1|^(2+(4*N-1)/(8*N^2)))),
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      EqOn Ω ΩV (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn r rV (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn φ φV (toUV n '' B0.regionII n Λ uIn) ∧
      IsDoubleNullSolution 3 Λ
        (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) Ω r φ ∧
      ConeInputs n Λ uIn r (fun p => Real.log (Ω p)) φ ∧
      let Dminus := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
      let c := b0c n
      let α := b0alpha n
      let lΩ : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
      (∀ u ∈ Set.Ico uIn 0,
          -- `phi on C0-` (L.1839)
          CH⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧ |φ (u, 0)| ≤ CH * |Real.log (-u)| ∧
          CH⁻¹ * |u|⁻¹ ≤ |partialU Dminus φ (u, 0)| ∧
          |partialU Dminus φ (u, 0)| ≤ CH * |u|⁻¹ ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] φ) (u, 0)| ≤ CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus φ))) (u, 0)| ≤
              CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
          -- `r on C0-` (L.1840)
          |r (u, 0) - -u / 2| ≤ CH * |u| ^ (c ^ 2 + 2) ∧
          |partialU Dminus r (u, 0) + 1 / 2| ≤ CH * |u| ^ (c ^ 2 + 1) ∧
          |partialV Dminus r (u, 0) - (kappaLN n (b0c n) Λ) / 2 * |u| ^ (c ^ 2 + 2)| ≤
            CH * (|(kappaLN n (b0c n) Λ) / 2 * |u| ^ (c ^ 2 + 2)| * |u| ^ (2 - α)) ∧
          -- `der r on C0-` (L.1841)
          (∀ i : ℕ, i ≤ 3 + 1 →
            |((partialV Dminus)^[i] r) (u, 0)| ≤ CH * |u| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
          |partialU Dminus r (u, 0)| ≤ CH ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
            |((partialV Dminus)^[i - 1] (partialU Dminus (partialV Dminus r))) (u, 0)| ≤
              CH * |u| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
          -- `Omega on C0-` (L.1842)
          CH⁻¹ * |u| ^ (c ^ 2) ≤ Ω (u, 0) ∧ Ω (u, 0) ≤ CH * |u| ^ (c ^ 2) ∧
          |partialU Dminus Ω (u, 0)| ≤ CH * |u| ^ (c ^ 2 - 1) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] lΩ) (u, 0)| ≤ CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus lΩ))) (u, 0)| ≤
              CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) := by
  obtain ⟨UH,hUH,CH,hCH,hNode⟩ := b0Hyp51_of_full_in41 n hn Λ C_I hΛ hC
  obtain ⟨UP,hUP,hUP1,hP⟩ := b0_source_cutoff n Λ hΛ
  obtain ⟨U3,hU3,hSource⟩ := B0in286.b0In31 n hn Λ hΛ
  refine ⟨min UP (min U3 UH),lt_min hUP (lt_min hU3 hUH),CH,hCH,?_⟩
  intro uIn huIn hu
  have huP : |uIn| ≤ UP := hu.trans (min_le_left _ _)
  have hu3s : |uIn| ≤ U3 := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu3 : uIn ∈ Ico (-U3) 0 := by
    refine ⟨?_,huIn⟩
    rw [abs_of_neg huIn] at hu3s
    linarith
  obtain ⟨ΩI,rI,φI,hB0In31⟩ := hSource uIn hu3
  refine ⟨ΩI,rI,φI,hB0In31,?_⟩
  intro ΩII rII φII ΩV rV φV hB0In41
  exact hNode uIn huIn (hu.trans ((min_le_right _ _).trans (min_le_right _ _))) (hP uIn huP) ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41

/-- Graph node B0-SOL#glue-across-C (BRANCH-ZERO L.114-144,L.197-296,L.393-398):
instantiate the landed IN31 producer and derive P1 from a parameter-only
cutoff. The ENTIRE named IN41 conclusion remains, with every unused clause.
No IN31, matching, raw estimate or cutoff proof-step hypothesis is exposed. -/
theorem b0Sol_glue_across_C_of_in41 (n : ℕ) (hn : 4 ≤ n)
    (Λ C_I : ℝ) (hΛ : Λ < 0) (hC : 0 < C_I) :
    ∃ U > 0,
    ∀ (uIn : ℝ) (huIn : uIn < 0), |uIn| ≤ U →
    ∃ ΩI rI φI : ℝ × ℝ → ℝ,
    ( let RI := B0.regionI n Λ uIn;
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI ΩI rI φI) ∧
      ContDiffOn ℝ ∞ ΩI RI ∧ ContDiffOn ℝ ∞ rI RI ∧ ContDiffOn ℝ ∞ φI RI ∧
      HasCenterData RI (phiCenterLog (b0c n)) ΩI rI φI ∧
      (∀ t ∈ Ico uIn 0, (t,t) ∈ RI) ∧
      (∀ p ∈ RI, p.1 = p.2 → partialU RI rI p = -(1/2) ∧
        hawkingMass Λ RI ΩI rI p = 0)) ∧
    ∀ ΩII rII φII ΩV rV φV : ℝ × ℝ → ℝ,
    ∀ (hB0In41 : let RI := B0.regionI n Λ uIn;
      let R := B0.regionII n Λ uIn;
      let RV := toUV n '' R;
      let q := b0c n ^ 2;
      let N : ℝ := n;
      let l : ℝ × ℝ → ℝ := fun p => Real.log (ΩV p);
      let dU := partialU RV;
      let dV := partialV RV;
      let uC : ℝ → ℝ := fun V => uCurve (b0c n) Λ (-|V| ^ (2 * n));
      let X1 : Fin 3 → ℝ × ℝ → ℝ := ![φI,fun p => Real.log (ΩI p),rI];
      let X2 : Fin 3 → ℝ × ℝ → ℝ := ![φII,fun p => Real.log (ΩII p),rII];
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (rI (uCurve (b0c n) Λ v,v)) *
          partialV RI φI (uCurve (b0c n) Λ v,v) /
          partialV RI rI (uCurve (b0c n) Λ v,v);
      let φC : ℝ → ℝ := fun u => φI (u,b0vC n Λ u);
      let φa := phiA (b0c n) Λ θC φC;
      let ψ : ℝ × ℝ → ℝ := fun p => φV p - φa (p.1,-|p.2|^(2*n));
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R ΩII rII φII) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RV ΩV rV φV) ∧
      (∀ p ∈ R,
        ΩV (toUV n p) = 2*N* |b0Vchart n p.2|^(2*N-1)*ΩII p ∧
        rV (toUV n p) = rII p ∧ φV (toUV n p) = φII p) ∧
      (∀ i, ∀ u ∈ Ico uIn 0,
        X1 i (u,b0vC n Λ u) = X2 i (u,b0vC n Λ u) ∧
        partialU RI (X1 i) (u,b0vC n Λ u) = partialU R (X2 i) (u,b0vC n Λ u) ∧
        partialV RI (X1 i) (u,b0vC n Λ u) = partialV R (X2 i) (u,b0vC n Λ u)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        Reg41Ext RV (coneC0minus uIn) (reg41PureVWord RV j φV) ∧
        Reg41Ext RV (coneC0minus uIn) (reg41PureVWord RV j l)) ∧
      (∀ p ∈ RV,
        C_I⁻¹* |p.1| ≤ rV p ∧ rV p ≤ C_I* |p.1| ∧
        C_I⁻¹*(|p.1|^(q+2)+|p.2|^(2*N-1)) ≤ dV rV p ∧
        dV rV p ≤ C_I*(|p.1|^(q+2)+|p.2|^(2*N-1)) ∧
        C_I⁻¹* |p.1|^q ≤ ΩV p ∧ ΩV p ≤ C_I* |p.1|^q ∧
        |dU φV p-b0c n/(|p.1|)| ≤ C_I* |p.1|^(1-b0alpha n) ∧
        |dU l p| ≤ C_I* |p.1|^(-1 : ℝ) ∧
        |rV p - -p.1/2| ≤ C_I* |p.1|^(q+2) ∧
        |dU rV p+1/2| ≤ C_I* |p.1|^2 ∧
        |dU (dU rV) p| ≤ C_I* |p.1| ∧
        |dU (dU (dV rV)) p| ≤ C_I* |p.1|^q ∧
        |dV φV p| ≤ C_I * (|p.2| ^ (N-1) * |p.1| ^ (-(1/2) : ℝ) + |p.1| ^ (q+1)) ∧
        |dU (dV φV) p| ≤ C_I * (|p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ) + |p.1| ^ q) ∧
        |dV l p| ≤ C_I * (|p.1| ^ (q+1) + |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dV (dV rV) p| ≤ C_I * (|p.1| ^ (2*q+3) +
          |p.1| ^ (q+2) * |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-2)) ∧
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ C_I * (|p.2| ^ (N-2) + |p.1| ^ (2*q+5/2)) ∧
        |dU (dV (dV φV)) p| ≤ C_I * (|p.1| ^ (-(3/2) : ℝ) * |p.2| ^ (N-2) + |p.1| ^ (2*q+1)) ∧
        |dU (dV l) p| ≤ C_I * (|p.1| ^ q + |p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ)) ∧
        |dV (dV l) p| ≤ C_I * (|p.1| ^ (2*q+2) + |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dU (dV (dV rV)) p| ≤ C_I * (|p.1| ^ (2*q+2) +
          |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+1)) ∧
        |dV (dV (dV rV)) p| ≤ C_I * (|p.1| ^ (3*q+4) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-3)) ∧
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤ C_I * (|p.1| ^ (3*q+7/2) + |p.2| ^ (N-3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+3/2)) ∧
        |dV (dV (dV l)) p| ≤ C_I * (|p.1| ^ (3*q+3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3) * |p.1| ^ (-(1/2) : ℝ)) ∧
        |dV (dV (dV (dV rV))) p| ≤ C_I * (|p.1| ^ (4*q+5) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3))) ∧
      (∀ p ∈ R,
        |partialV R rII p - dvRA (b0c n) Λ p| ≤
          C_I*(|dvRA (b0c n) Λ p| * |p.1|^(2-b0alpha n))) ∧
      (∀ p ∈ R,
        |φa p-(-b0c n*Real.log (-p.1)+2*b0c n*Real.log 2)| ≤
          C_I* |p.1|^(2-b0alpha n)) ∧
      EqOn φa φII (B0.curveC n Λ uIn) ∧
      (∀ p ∈ RV,
        let E := regionIIRect n (b0c n) Λ uIn p.1 p.2;
        let ψV := partialV E ψ;
        (∫ W in b0VC n Λ p.1..p.2, ψV (p.1,W)^2) +
          (∫ u in p.1..uC p.2, ∫ W in b0VC n Λ u..p.2,
            |u|⁻¹*ψV (u,W)^2) ≤
          |p.1|^(2+(4*N-1)/(8*N^2)))),
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (EqOn Ω ΩI (B0.regionI n Λ uIn) ∧ EqOn r rI (B0.regionI n Λ uIn) ∧
        EqOn φ φI (B0.regionI n Λ uIn)) ∧
      (EqOn Ω ΩII (B0.regionII n Λ uIn) ∧ EqOn r rII (B0.regionII n Λ uIn) ∧
        EqOn φ φII (B0.regionII n Λ uIn)) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (b0D uIn) Ω r φ) ∧
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ω r φ ∧
      (∀ u ∈ Ico uIn 0,
        r (u,u) = 0 ∧ partialU (b0D uIn) r (u,u) = -(1/2) ∧
        hawkingMass Λ (b0D uIn) Ω r (u,u) = 0) ∧
      (let X1 : Fin 3 → ℝ × ℝ → ℝ := ![φI,fun p => Real.log (ΩI p),rI];
       let X2 : Fin 3 → ℝ × ℝ → ℝ := ![φII,fun p => Real.log (ΩII p),rII];
       ∀ i, ∀ u ∈ Ico uIn 0, ∀ j : ℕ,
         iteratedFDerivWithin ℝ j (X1 i) (B0.regionI n Λ uIn) (u,b0vC n Λ u) =
           iteratedFDerivWithin ℝ j (X2 i) (B0.regionII n Λ uIn) (u,b0vC n Λ u)) := by
  obtain ⟨UP,hUP,hUP1,hP⟩ := b0_source_cutoff n Λ hΛ
  obtain ⟨U3,hU3,hSource⟩ := B0in286.b0In31 n hn Λ hΛ
  refine ⟨min UP (U3),lt_min hUP (hU3),?_⟩
  intro uIn huIn hu
  have huP : |uIn| ≤ UP := hu.trans (min_le_left _ _)
  have hu3s : |uIn| ≤ U3 := hu.trans (min_le_right _ _)
  have hu3 : uIn ∈ Ico (-U3) 0 := by
    refine ⟨?_,huIn⟩
    rw [abs_of_neg huIn] at hu3s
    linarith
  obtain ⟨ΩI,rI,φI,hB0In31⟩ := hSource uIn hu3
  refine ⟨ΩI,rI,φI,hB0In31,?_⟩
  intro ΩII rII φII ΩV rV φV hB0In41
  exact b0Sol_glue_across_C_of_inputs n hn Λ C_I hΛ hC uIn huIn (hP uIn huP) ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41

end CriticalCollapse.B0ChainA
