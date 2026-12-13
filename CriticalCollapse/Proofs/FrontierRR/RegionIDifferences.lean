module

public import CriticalCollapse.Proofs.RrChainB.ConstructedContracts
public import CriticalCollapse.Proofs.Prio7.SourceDeltaContract
public import CriticalCollapse.Proofs.RrChainB.DBConstructed
public import CriticalCollapse.Proofs.RrChainB.ConstructedConsequences
public import CriticalCollapse.Proofs.Prio7.SourceC2Cutoff
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry
public import CriticalCollapse.Proofs.RrChainB.E2SourceGamma

@[expose] public section
namespace CriticalCollapse.FrontierRR
open Set DoubleNull NCData Ri211 RiEps Elem GammaCe RrChainA RrChainB Prio7 Rrx294

/-- Graph node RR-63-D (RR-63D-64C1 §1.1 and RR-63D-C2 §1.3).
The stronger quotient loss implies the stated second-order loss on Region I. -/
private theorem quotientPower {U V b theta : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hVU : V ≤ U) (ht : 0 ≤ theta) :
    U^(b+theta)*V^(-b-1-theta) ≤ U^b*V^(-b-1)*(U/V)^(4*theta) := by
  have hX : 1 ≤ U/V := (one_le_div hV).2 hVU
  calc
    _ = U^b*V^(-b-1)*(U/V)^theta := by
      rw [Real.rpow_add hU, show -b-1-theta = -b-1+(-theta) by ring,
        Real.rpow_add hV,Real.div_rpow hU.le hV.le,Real.rpow_neg hV.le,div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity)

/-- Graph node RR-63-D (RR-63D-64C1 §1.1).
On the matching curve the DB first outgoing scalar bound has the
RevO2 item 3 loss. -/
private theorem curveFirstScalar
    {U V K a b delta theta C eps value : ℝ}
    (hU : 0 < U) (hU₁ : U ≤ 1) (hV : 0 < V) (hVU : V ≤ U)
    (hK : 1 ≤ K) (ha : 0 ≤ a) (ht : 0 ≤ theta)
    (hC : 0 ≤ C) (he : 0 ≤ eps)
    (hcurve : V ≤ K*U^(a+2))
    (h : |value| ≤ C*eps*(U^(b+1)*V^(-b)*(U/V)^theta+U^(delta-4*theta))) :
    |value| ≤ (C*(1+K^(4*theta)))*eps*(U^(b+1)*V^(-b)+U^delta)*(U/V)^(4*theta) := by
  have hx : 1 ≤ U/V := (one_le_div hV).2 hVU
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hp : V ≤ K*U^2 := by
    refine hcurve.trans (mul_le_mul_of_nonneg_left ?_ hK0.le)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU₁ (by linarith)
  have hInv : U⁻¹ ≤ K*(U/V) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hV).2
    calc
      U⁻¹*V = V/U := by ring
      _ ≤ K*U := (div_le_iff₀ hU).2 (by simpa only [pow_two,mul_assoc] using hp)
  have hInvPow : U^(-4*theta) ≤ K^(4*theta)*(U/V)^(4*theta) := by
    calc
      _ = (U⁻¹)^(4*theta) := by rw [Real.inv_rpow hU.le, ← Real.rpow_neg hU.le]; congr 1; ring
      _ ≤ (K*(U/V))^(4*theta) := Real.rpow_le_rpow (by positivity) hInv (by positivity)
      _ = _ := Real.mul_rpow hK0.le (by positivity)
  have hP : U^(delta-4*theta) ≤ U^delta*(K^(4*theta)*(U/V)^(4*theta)) := by
    rw [show delta-4*theta = delta+(-4*theta) by ring,Real.rpow_add hU]
    gcongr
  have hX : (U/V)^theta ≤ (U/V)^(4*theta) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  refine h.trans ?_
  calc
    _ ≤ C*eps*(U^(b+1)*V^(-b)*(U/V)^(4*theta)+
        U^delta*(K^(4*theta)*(U/V)^(4*theta))) := by gcongr
    _ ≤ _ := by
      have h₁ : 0 ≤ C*eps*(U^(b+1)*V^(-b))*(U/V)^(4*theta)*K^(4*theta) := by positivity
      have h₂ : 0 ≤ C*eps*U^delta*(U/V)^(4*theta) := by positivity
      nlinarith only [h₁,h₂]

/-- Graph node RR-63-D (RR-63D-64C1 §1 and RR-63D-C2 §2).
Use a common coefficient for the Region I bootstrap, first differences and
improved-radius estimates at one point. -/
private theorem firstDifferenceRows
    {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} {f dr dl F : ℝ × ℝ → ℝ}
    {t C CC CB CI eps theta c r : ℝ} {onCurve : Prop}
    (hCC : CC ≤ C) (hCB : CB ≤ C) (hCI : CI ≤ C)
    (he : 0 ≤ eps) (hr : 0 ≤ r) (ht : 0 ≤ theta) :
    let u := |p.1|
    let v := |p.2|
    let X := |p.1/p.2|
    let alpha := c^2*(c^2+1)
    let δ := 1+alpha/(2*c^2)-alpha
    let Z := u^(c^2-1/2+theta)*v^(-c^2-1/2-theta)
    (deltaEnergy D f t p ≤ CC*eps^2*r*u^(2-alpha+alpha*(1-c^2)/c^2-4*theta) ∧
      |dl p| ≤ CC*eps*u^(2-alpha-4*theta) ∧
      |partialV D dr p| ≤ CC*eps*r^2*X^(c^2+theta) ∧
      |partialU D dr p| ≤ CC*eps*r*u ∧ |dr p| ≤ CC*eps*r^2*u) →
    (|f p| ≤ CB*eps*r*u^(δ-2*theta) ∧
      |partialU D f p| ≤ CB*eps*u^(δ-4*theta) ∧
      |partialV D f p| ≤ CB*eps*(u^(c^2+1)*v^(-c^2)*X^theta+u^(δ-4*theta)) ∧
      |partialU D (partialV D dr) p| ≤ CB*eps*theta⁻¹*r*X^(c^2+theta) ∧
      |partialV D (partialV D dr) p| ≤ CB*eps*theta⁻¹*r*X^(c^2+1+theta) ∧
      |partialV D dl p| ≤ CB*eps/v ∧
      |F p| ≤ CB*eps*theta⁻¹*r^2*Z) →
    (deltaEnergy D f t p ≤ CI*theta⁻¹^2*eps^2*r^5*Z^2 ∧
      |f p| ≤ CI*eps*theta⁻¹*min (r^3*Z) (r^2*Z*v) ∧
      |partialV D f p| ≤ CI*eps*theta⁻¹*r^2*Z ∧
      |partialU D f p| ≤ CI*eps*theta⁻¹*r^2*Z) →
    (onCurve → |partialV D f p| ≤ C*eps*(u^(c^2+1)*v^(-c^2)+u^δ)*X^(4*theta)) →
      deltaEnergy D f t p ≤ C*eps^2*r*u^(2-alpha+alpha*(1-c^2)/c^2-4*theta) ∧
      |dl p| ≤ C*eps*u^(2-alpha-4*theta) ∧
      |partialV D dr p| ≤ C*eps*r^2*X^(c^2+theta) ∧
      |partialU D dr p| ≤ C*eps*r*u ∧ |dr p| ≤ C*eps*r^2*u ∧
      |f p| ≤ C*eps*r*u^(δ-2*theta) ∧
      |partialU D f p| ≤ C*eps*u^(δ-4*theta) ∧
      |partialV D f p| ≤ C*eps*(u^(c^2+1)*v^(-c^2)*X^theta+u^(δ-4*theta)) ∧
      (onCurve →
        |partialV D f p| ≤ C*eps*(u^(c^2+1)*v^(-c^2)+u^δ)*X^(4*theta)) ∧
      |partialU D (partialV D dr) p| ≤ C*eps*theta⁻¹*r*X^(c^2+theta) ∧
      |partialV D (partialV D dr) p| ≤ C*eps*theta⁻¹*r*X^(c^2+1+theta) ∧
      |partialV D dl p| ≤ C*eps/v ∧
      |F p| ≤ C*eps*theta⁻¹*r^2*Z ∧
      deltaEnergy D f t p ≤ C*theta⁻¹^2*eps^2*r^5*Z^2 ∧
      |f p| ≤ C*eps*theta⁻¹*min (r^3*Z) (r^2*Z*v) ∧
      |partialV D f p| ≤ C*eps*theta⁻¹*r^2*Z ∧
      |partialU D f p| ≤ C*eps*theta⁻¹*r^2*Z := by
  intro u v X alpha δ Z hBase hFirst hImproved hCurve
  have hi : 0 ≤ theta⁻¹ := inv_nonneg.mpr ht
  obtain ⟨hE,hLog,hRv,hRu,hR⟩ := hBase
  obtain ⟨hD0,hD1u,hD1v,hD2ruv,hD2rvv,hDl,hF⟩ := hFirst
  obtain ⟨hE2,hI3,hI4v,hI4u⟩ := hImproved
  refine ⟨hE.trans ?_,hLog.trans ?_,hRv.trans ?_,hRu.trans ?_,hR.trans ?_,
    hD0.trans ?_,hD1u.trans ?_,hD1v.trans ?_,hCurve,hD2ruv.trans ?_,hD2rvv.trans ?_,
    hDl.trans ?_,hF.trans ?_,hE2.trans ?_,hI3.trans ?_,hI4v.trans ?_,hI4u.trans ?_⟩
  all_goals gcongr

/-- Graph node RR-63-D (RR-63D-C2 §1.3).
Use the reviewed quotient losses and one coefficient for the second
differences, including the pure incoming radius derivative. -/
private theorem secondDifferenceRows
    {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} {f dr F : ℝ × ℝ → ℝ}
    {C CD eps theta c r : ℝ}
    (hCD : CD ≤ C) (hV2C : CD*theta⁻¹^2 ≤ C) (hU2C : CD*theta⁻¹ ≤ C)
    (hCD₀ : 0 ≤ CD) (he₀ : 0 ≤ eps) (hr₀ : 0 ≤ r) (ht₀ : 0 ≤ theta)
    (huPos : 0 < |p.1|) (hvPos : 0 < |p.2|) (hvu : |p.2| ≤ |p.1|) (huLe : |p.1| ≤ 1) :
    let u := |p.1|
    let v := |p.2|
    let X := |p.1/p.2|
    (|partialV D F p| ≤ CD*eps*theta⁻¹*r/v*X^(c^2+theta) ∧
     |partialV D (partialV D f) p| ≤ CD*eps*theta⁻¹^2*r*u^(c^2+theta)*v^(-c^2-1-theta) ∧
     |partialU D (partialV D (partialV D f)) p| ≤
       CD*eps*theta⁻¹^2*u^(c^2+theta)*v^(-c^2-1-theta) ∧
     |partialU D (partialV D f) p| ≤ CD*eps*theta⁻¹*r*u^(c^2-1/2+theta)*v^(-c^2-1/2-theta) ∧
     |partialU D (partialV D (partialV D dr)) p| ≤ CD*eps*theta⁻¹*X^(c^2+1+theta) ∧
     |partialU D (partialU D dr) p| ≤ CD*eps*theta⁻¹*u) →
    |partialV D F p| ≤ C*eps*theta⁻¹*r/v*X^(c^2+theta) ∧
    |partialV D (partialV D f) p| ≤ C*eps*r*u^(c^2)*v^(-c^2-1)*X^(4*theta) ∧
    |partialU D (partialV D (partialV D f)) p| ≤
      C*eps*theta⁻¹^2*u^(c^2+theta)*v^(-c^2-1-theta) ∧
    |partialU D (partialV D f) p| ≤
      C*eps*r*u^(c^2-1/2)*v^(-c^2-1/2)*X^(4*theta) ∧
    |partialU D (partialV D (partialV D dr)) p| ≤ C*eps*theta⁻¹*X^(c^2+1+theta) ∧
    |partialU D (partialU D dr) p| ≤ C*eps*u^(1-4*theta) := by
  intro u v X hRows
  have hinv : 0 ≤ theta⁻¹ := inv_nonneg.mpr ht₀
  have hC₀ : 0 ≤ C := hCD₀.trans hCD
  obtain ⟨hFv,hD2v,hD3uvv,hD2uv,hD3r,hD2uu⟩ := hRows
  have hAbsDiv : |p.1/p.2| = |p.1|/|p.2| := abs_div _ _
  dsimp only [u,v,X] at *
  refine ⟨hFv.trans (by gcongr),?_,hD3uvv.trans (by gcongr),?_,hD3r.trans (by gcongr),?_⟩
  ·
    rw [hAbsDiv]
    refine hD2v.trans ?_
    calc
      _ ≤ (CD*theta⁻¹^2)*eps*r*
          (|p.1|^(c^2)*|p.2|^(-c^2-1)*(|p.1|/|p.2|)^(4*theta)) := by
        rw [show -c^2-1-theta = -(c^2)-1-theta by ring]
        have h := quotientPower (b := c^2) huPos hvPos hvu ht₀
        calc
          _ = (CD*theta⁻¹^2)*eps*r*(|p.1|^(c^2+theta)*|p.2|^(-(c^2)-1-theta)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := by
        calc
          _ ≤ C*eps*r*(|p.1|^(c^2)*|p.2|^(-c^2-1)*(|p.1|/|p.2|)^(4*theta)) := by gcongr
          _ = _ := by ring
  ·
    rw [hAbsDiv]
    refine hD2uv.trans ?_
    have h := quotientPower (b := c^2-1/2) huPos hvPos hvu ht₀
    rw [show -(c^2-1/2)-1-theta = -c^2-1/2-theta by ring,
      show -(c^2-1/2)-1 = -c^2-1/2 by ring] at h
    calc
      _ = (CD*theta⁻¹)*eps*r*(|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)) := by ring
      _ ≤ (CD*theta⁻¹)*eps*r*
          (|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)*(|p.1|/|p.2|)^(4*theta)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := by
        calc
          _ ≤ C*eps*r*
              (|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)*(|p.1|/|p.2|)^(4*theta)) := by gcongr
          _ = _ := by ring
  ·
    refine hD2uu.trans ?_
    have hpw : |p.1| ≤ |p.1|^(1-4*theta) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge huPos huLe
        (show 1-4*theta ≤ 1 by linarith)
    calc
      _ = (CD*theta⁻¹)*eps*|p.1| := by ring
      _ ≤ _ := by gcongr

/-- Graph node RR-63-D (P63-65-RERUNS §3.4, RR-63D-64C1 §1, RR-63D-C2 §§1–5).
The prescribed Region I development has the double-null difference estimates,
including the improved energy, centre cancellation and the reviewed second
derivatives, with one constant and cutoffs fixed before the source indices. -/
theorem rr63D_constructedSourceContract {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ uRR > 0, ∃ epsRR > 0, ∃ C > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) 0, ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      ∃ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
        S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn ∧
        S.domainEps = regionIEps uIn (uEps eps) c L eps ∧
        EqOn S.OmegaSq (MiscBGB.bgSourceLapse hn hL uIn) S.domain ∧
        EqOn S.radius (MiscBGB.bgSourceRadius hn hL uIn) S.domain ∧
        EqOn S.phi (fun p => (c/b0c n)*MiscBGB.bgSourceScalar hn hL uIn p) S.domain ∧
        HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi ∧
        HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps ∧
        let D := S.domainEps
        let f := scalarDifference S.phi S.phiEps eps
        let dr := radiusDifference S.radius S.radiusEps
        let g := Model2.renormLapse D S.OmegaSq S.radius
        let ge := Model2.renormLapse D S.OmegaEpsSq S.radiusEps
        let dl := logarithmicGammaDifference g ge eps
        let F := scalarDifferenceForcing D S.radius S.radiusEps S.phi eps
        let alpha := c^2*(c^2+1)
        let δ := 1+alpha/(2*c^2)-alpha
        ContDiffOn ℝ 3 f D ∧
        (∀ s ∈ Icc uIn (uEps eps),
          let trace := fun t => S.phiEps (t,t)
          let seg := Icc uIn (uEps eps)
          let jet := derivWithin (derivWithin trace seg) seg s
          partialU D S.radiusEps (s,s) = -1/2 ∧
          partialU D (partialV D S.radiusEps) (s,s) = 0 ∧
          partialV D (partialV D S.radiusEps) (s,s) = 0 ∧
          partialU D (partialU D S.radiusEps) (s,s) = 0 ∧
          partialU D S.phiEps (s,s) = partialV D S.phiEps (s,s) ∧
          partialU D (partialV D S.phiEps) (s,s) = jet/8 ∧
          partialV D (partialV D S.phiEps) (s,s) = 3*jet/8 ∧
          partialU D (partialU D S.phiEps) (s,s) = 3*jet/8 ∧
          ∀ i j : ℕ, i+j ≤ 3 → (partialU D)^[i] ((partialV D)^[j] f) (s,s) = 0) ∧
        (∀ v ∈ Icc (uEps eps) (vCurveEps c L eps (uEps eps)),
          f (uEps eps,v) = 0 ∧ partialV D f (uEps eps,v) = 0 ∧
          dr (uEps eps,v) = 0 ∧ partialV D dr (uEps eps,v) = 0 ∧ dl (uEps eps,v) = 0) ∧
        ∀ p ∈ D,
          let u := |p.1|
          let v := |p.2|
          let X := |p.1/p.2|
          let r := S.radius p
          let Z := u^(c^2-1/2+theta)*v^(-c^2-1/2-theta)
          deltaEnergy D f (uEps eps) p ≤ C*eps^2*r*u^(2-alpha+alpha*(1-c^2)/c^2-4*theta) ∧
          |dl p| ≤ C*eps*u^(2-alpha-4*theta) ∧
          |partialV D dr p| ≤ C*eps*r^2*X^(c^2+theta) ∧
          |partialU D dr p| ≤ C*eps*r*u ∧ |dr p| ≤ C*eps*r^2*u ∧
          |f p| ≤ C*eps*r*u^(δ-2*theta) ∧
          |partialU D f p| ≤ C*eps*u^(δ-4*theta) ∧
          |partialV D f p| ≤ C*eps*(u^(c^2+1)*v^(-c^2)*X^theta+u^(δ-4*theta)) ∧
          (p.2 = vCurveEps c L eps p.1 →
            |partialV D f p| ≤ C*eps*(u^(c^2+1)*v^(-c^2)+u^δ)*X^(4*theta)) ∧
          |partialU D (partialV D dr) p| ≤ C*eps*theta⁻¹*r*X^(c^2+theta) ∧
          |partialV D (partialV D dr) p| ≤ C*eps*theta⁻¹*r*X^(c^2+1+theta) ∧
          |partialV D dl p| ≤ C*eps/v ∧
          |F p| ≤ C*eps*theta⁻¹*r^2*Z ∧
          deltaEnergy D f (uEps eps) p ≤ C*theta⁻¹^2*eps^2*r^5*Z^2 ∧
          |f p| ≤ C*eps*theta⁻¹*min (r^3*Z) (r^2*Z*v) ∧
          |partialV D f p| ≤ C*eps*theta⁻¹*r^2*Z ∧
          |partialU D f p| ≤ C*eps*theta⁻¹*r^2*Z ∧
          |partialV D F p| ≤ C*eps*theta⁻¹*r/v*X^(c^2+theta) ∧
          |partialV D (partialV D f) p| ≤ C*eps*r*u^(c^2)*v^(-c^2-1)*X^(4*theta) ∧
          |partialU D (partialV D (partialV D f)) p| ≤
            C*eps*theta⁻¹^2*u^(c^2+theta)*v^(-c^2-1-theta) ∧
          |partialU D (partialV D f) p| ≤
            C*eps*r*u^(c^2-1/2)*v^(-c^2-1/2)*X^(4*theta) ∧
          |partialU D (partialV D (partialV D dr)) p| ≤ C*eps*theta⁻¹*X^(c^2+1+theta) ∧
          |partialU D (partialU D dr) p| ≤ C*eps*u^(1-4*theta) ∧
          |ge p-g p| ≤ C*eps*X^(c^2+4*theta) ∧
          |partialV D (fun q => ge q-g q) p| ≤ C*eps*v⁻¹*X^(c^2+4*theta) ∧
          |partialV D (partialV D (fun q => ge q-g q)) p| ≤ C*eps/v^2*X^(c^2+4*theta) := by
  intro theta
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 40*(n:ℝ) := by positivity
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  obtain ⟨CB,hCB,UB,hUB,eB,heB,HB⟩ := rr63Db_constructedSourceContract hn hL ht
  obtain ⟨CC,hCC,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨UI,hUI,eI,heI,CI,hCI,T,hT,HI⟩ := rr63Dc2I2_uniformSourceContract hn hL ht
  obtain ⟨UJ,hUJ,eJ,heJ,HJ⟩ := rr63Dc2J_actualRegion hn hL
  obtain ⟨CD,hCD,UD,hUD,eD,heD,HD⟩ := rr63Dc2_sourceContractOnCutoff hn hL heta
  obtain ⟨CG,hCG,UG,hUG,eG,heG,HG⟩ := rr63E_sourceContract hn hL ht
  obtain ⟨CG₂,hCG₂,UG₂,hUG₂,eG₂,heG₂,HG₂⟩ := rr63Dc2E2_sourceContract hn hL heta
  obtain ⟨eW,heW,heW₁,HW⟩ := rrP_regionWidths hn hL
  obtain ⟨_,_,K₀,hK₀,HK⟩ := rrP_uniformCurveCoefficient hn hL
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hx : x < 1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
  have hpower : 0 < 2-x*(x+1) := by
    have hx₀ : 0 ≤ x := div_nonneg (by linarith only [hnR]) (by positivity)
    nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < x+2 by positivity)]
  obtain ⟨UP,hUP,HP⟩ := LocRi191.improveA3_small_rpow T _ hT.le hpower
  obtain ⟨eP1,heP1,_⟩ := rrP_cutoffPower_threshold (show 0 < theta/2 by linarith [ht.1])
  obtain ⟨e5,he5,_⟩ := rrP_cutoffPower_threshold
    (show 0 < eta/(80*(n:ℝ)) by positivity [heta.1])
  let eP4 := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let eWork := min (min (min eB eC) (min (min eI eJ) (min eD eW))) (min eG eG₂)
  let e := min (1/(200*(n:ℝ)^2)) (min eP1 (min eP4 (min e5 eWork)))
  let U := min (min 1 (min (min UB UC) (min (min UI UJ) (min UD UP)))) (min UG UG₂)
  let K := max 1 K₀
  let C := CC+CB+CI+CD+CD*theta⁻¹^2+CD*theta⁻¹+CB*(1+K^(4*theta))+CG+CG₂*theta⁻¹^3
  have ht₀ : 0 ≤ theta := ht.1.le
  have hK : 1 ≤ K := le_max_left _ _
  have hUCuts : U ≤ 1 ∧ U ≤ UB ∧ U ≤ UC ∧ U ≤ UI ∧ U ≤ UJ ∧ U ≤ UD ∧ U ≤ UP ∧
      U ≤ UG ∧ U ≤ UG₂ := by
    simp [U,min_le_iff]
  obtain ⟨hU₁,hUB',hUC',hUI',hUJ',hUD',hUP',hUG',hUG₂'⟩ := hUCuts
  have heWork : e ≤ eWork := by simp [e,min_le_iff]
  have heP4' : e ≤ eP4 := by simp [e,min_le_iff]
  have heCuts : eWork ≤ eB ∧ eWork ≤ eC ∧ eWork ≤ eI ∧ eWork ≤ eJ ∧ eWork ≤ eD ∧
      eWork ≤ eW ∧ eWork ≤ eG ∧ eWork ≤ eG₂ := by
    simp [eWork,min_le_iff]
  obtain ⟨heB',heC',heI',heJ',heD',heW',heG',heG₂'⟩ := heCuts
  have heWork0 : 0 < eWork := lt_min
    (lt_min (lt_min heB heC) (lt_min (lt_min heI heJ) (lt_min heD heW))) (lt_min heG heG₂)
  have hPos : 0 < eP4 := by dsimp [eP4]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCbase : CC+CB+CI+CD ≤ C := by
    dsimp only [C]
    linarith only [show 0 ≤ CD*theta⁻¹^2 by positivity,
      show 0 ≤ CD*theta⁻¹ by positivity, show 0 ≤ CB*(1+K^(4*theta)) by positivity,
      hCG, show 0 ≤ CG₂*theta⁻¹^3 by positivity]
  have hCC' : CC ≤ C := (by linarith only [hCB,hCI,hCD] : CC ≤ CC+CB+CI+CD).trans hCbase
  have hCB' : CB ≤ C := (by linarith only [hCC,hCI,hCD] : CB ≤ CC+CB+CI+CD).trans hCbase
  have hCI' : CI ≤ C := (by linarith only [hCC,hCB,hCD] : CI ≤ CC+CB+CI+CD).trans hCbase
  have hCD' : CD ≤ C := (by linarith only [hCC,hCB,hCI] : CD ≤ CC+CB+CI+CD).trans hCbase
  have hV2C : CD*theta⁻¹^2 ≤ C := by
    dsimp only [C]
    linarith only [hCC,hCB,hCI,hCD,show 0 ≤ CD*theta⁻¹ by positivity,
      show 0 ≤ CB*(1+K^(4*theta)) by positivity,hCG,show 0 ≤ CG₂*theta⁻¹^3 by positivity]
  have hU2C : CD*theta⁻¹ ≤ C := by
    dsimp only [C]
    linarith only [hCC,hCB,hCI,hCD,show 0 ≤ CD*theta⁻¹^2 by positivity,
      show 0 ≤ CB*(1+K^(4*theta)) by positivity,hCG,show 0 ≤ CG₂*theta⁻¹^3 by positivity]
  have hCurveC : CB*(1+K^(4*theta)) ≤ C := by
    dsimp only [C]
    linarith only [hCC,hCB,hCI,hCD,show 0 ≤ CD*theta⁻¹^2 by positivity,
      show 0 ≤ CD*theta⁻¹ by positivity,hCG,show 0 ≤ CG₂*theta⁻¹^3 by positivity]
  have hCG' : CG ≤ C := by
    dsimp only [C]
    linarith only [hCbase, hCC,hCB,hCI,hCD,show 0 ≤ CD*theta⁻¹^2 by positivity,
      show 0 ≤ CD*theta⁻¹ by positivity,show 0 ≤ CB*(1+K^(4*theta)) by positivity,
      show 0 ≤ CG₂*theta⁻¹^3 by positivity]
  have hCG₂' : CG₂*theta⁻¹^3 ≤ C := by
    dsimp only [C]
    linarith only [hCC,hCB,hCI,hCD,show 0 ≤ CD*theta⁻¹^2 by positivity,
      show 0 ≤ CD*theta⁻¹ by positivity,show 0 ≤ CB*(1+K^(4*theta)) by positivity,hCG]
  refine ⟨U,lt_min (lt_min (by norm_num) (lt_min (lt_min hUB hUC)
    (lt_min (lt_min hUI hUJ) (lt_min hUD hUP)))) (lt_min hUG hUG₂),e,
    lt_min (by positivity) (lt_min heP1 (lt_min hPos (lt_min he5 heWork0))),C,hC,?_⟩
  intro c hc uIn hu eps he
  have liftU {t : ℝ} (h : U ≤ t) : uIn ∈ Ico (-t) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {t : ℝ} (h : e ≤ t) : eps ∈ Ioo 0 (min t (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min h le_rfl)⟩
  have cutE {t : ℝ} (h : eWork ≤ t) : eps ∈ Ioo 0 (min t (eps1 uIn)) :=
    liftE (heWork.trans h)
  have he16 : e ≤ 1/16 := (heWork.trans heW').trans heW₁
  have he16' : eps ≤ 1/16 := (he.2.le.trans (min_le_left _ _)).trans he16
  have heP4'' : eps ≤ eP4 := (he.2.le.trans (min_le_left _ _)).trans heP4'
  have hu₁ : -1 ≤ uIn := (liftU hU₁).1
  have hAbs : |uIn| ≤ UP := by rw [abs_of_neg hu.2]; linarith only [(liftU hUP').1]
  have hSmall : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*T) := by
    rw [hc]
    exact (le_div_iff₀ (by positivity : 0 < 2*T)).2 (by
      have h := HP |uIn| ⟨abs_nonneg _,hAbs⟩
      nlinarith only [h])
  obtain ⟨S,hDom,hD,hO,hr,hφ,hCentre,hCentreE,dbRows⟩ :=
    HB c hc uIn (liftU hUB') eps (cutE heB')
  have hBsol := S.solution
  have hEsol := S.solutionEps
  have hBc := hCentre
  have hEc := hCentreE
  rw [hDom] at hBsol hBc
  rw [hD] at hEsol hEc
  have hJets := HJ c uIn eps hc (liftU hUJ') (cutE heJ')
    S.OmegaSq S.radius S.phi S.OmegaEpsSq S.radiusEps S.phiEps hBsol hBc hEsol hEc
  rw [← hD] at hJets
  have hF1 := rrF1D_sourceContract hn hL hc hU₁ he16 heP4'
    uIn hu eps he S hDom hD hCentre hCentreE
  refine ⟨S,hDom,hD,hO,hr,hφ,hCentre,hCentreE,hJets.1,hJets.2,hF1.2,?_⟩
  intro p hp
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hD ▸ hp
  obtain ⟨huNeg,hvNeg,_,hvu,huLe,_,_,_⟩ :=
    HW c eps uIn hc he.1 ((cutE heW').2.le.trans (min_le_left _ _)) hu₁ p hpR
  have huPos := abs_pos.mpr huNeg.ne
  have hvPos := abs_pos.mpr hvNeg.ne
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hDsub : S.domainEps ⊆ S.domain := by
    rw [hDom,hD]
    exact rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16' hu₁ heP4''
  have hr₀ := (hCentre.1 p (hDsub hp)).1
  have hγ : EqOn (Model2.renormLapse S.domain S.OmegaSq S.radius)
      (Model2.renormLapse S.domainEps S.OmegaSq S.radius) S.domainEps := by
    intro q hq
    unfold Model2.renormLapse
    rw [Model2.partialV_subset hDsub S.solutionEps.2.1 hq
      (S.solution.2.2.2.1.differentiableOn (by norm_num) q (hDsub hq))]
  obtain ⟨hE,hLog,hRv,hRu,hR⟩ :=
    HC c hc uIn (liftU hUC') eps (cutE heC') S hDom hD hCentre hCentreE p hp
  change |logarithmicGammaDifference (Model2.renormLapse S.domain S.OmegaSq S.radius)
    (Model2.renormLapse S.domainEps S.OmegaEpsSq S.radiusEps) eps p| ≤ _ at hLog
  rw [logarithmicGammaDifference,hγ hp] at hLog
  obtain ⟨hD0,hD1u,hD1v,hD2ruv,hD2rvv,hDl,_,hF⟩ := dbRows p hp
  obtain ⟨hE2,hI3,hI4v,hI4u,_⟩ :=
    HI c hc uIn (liftU hUI') hSmall eps (cutE heI') S hDom hD hCentre hCentreE p hp
  have hSecond := HD c hc uIn (liftU hUD') eps (cutE heD') S hDom hD hCentre hCentreE p hp
  obtain ⟨hG0,hG1⟩ :=
    HG c hc uIn (liftU hUG') eps (cutE heG') S hDom hD hCentre hCentreE p hp
  have hGammaEq : EqOn
      (fun q => Model2.renormLapse S.domainEps S.OmegaEpsSq S.radiusEps q -
        Model2.renormLapse S.domain S.OmegaSq S.radius q)
      (fun q => Model2.renormLapse S.domainEps S.OmegaEpsSq S.radiusEps q -
        Model2.renormLapse S.domainEps S.OmegaSq S.radius q) S.domainEps :=
    fun q hq => congrArg (fun g => Model2.renormLapse S.domainEps S.OmegaEpsSq S.radiusEps q - g) (hγ hq)
  have hG2 := HG₂ c hc uIn (liftU hUG₂') eps (cutE heG₂') S hDom hD hCentre hCentreE p hp
  have he₀ := he.1.le
  have hAbsDiv : |p.1/p.2| = |p.1|/|p.2| := abs_div _ _
  have hOnCurve (hEq : p.2 = vCurveEps c L eps p.1) :
      |partialV S.domainEps (scalarDifference S.phi S.phiEps eps) p| ≤
        C*eps*(|p.1|^(c^2+1)*|p.2|^(-c^2)+
          |p.1|^(1+c^2*(c^2+1)/(2*c^2)-c^2*(c^2+1)))*|p.1/p.2|^(4*theta) := by
    have hShift := rrP_parameterShifts hc0 hc1 he₀ he16'
    have hd : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith [hShift.2.2.2.1])
    have hKe := (HK c eps hc he₀ he16').2.trans (le_max_right _ _ : K₀ ≤ K)
    have hCurve : |p.2| ≤ K*|p.1|^((cEps c eps)^2+2) := by
      rw [abs_of_neg hvNeg, hEq, rrP_curveFormula hd, neg_neg]
      gcongr
    have h := curveFirstScalar huPos huLe hvPos hvu hK (sq_nonneg (cEps c eps))
      ht₀ hCB.le he₀ hCurve (hAbsDiv ▸ hD1v)
    rw [hAbsDiv]
    exact h.trans (by gcongr)
  obtain ⟨e₀,l₀,rv,ru,r₀,d₀,du,dv,cv,ruv,rvv,dl,f₀,e₂,d₃,iV,iU⟩ :=
    firstDifferenceRows (c := c) (t := uEps eps) (onCurve := p.2 = vCurveEps c L eps p.1)
      (f := scalarDifference S.phi S.phiEps eps) (dr := radiusDifference S.radius S.radiusEps)
      (F := scalarDifferenceForcing S.domainEps S.radius S.radiusEps S.phi eps)
      hCC' hCB' hCI' he₀ hr₀ ht₀ ⟨hE,hLog,hRv,hRu,hR⟩
      ⟨hD0,hD1u,hD1v,hD2ruv,hD2rvv,hDl,hF⟩ ⟨hE2,hI3,hI4v,hI4u⟩ hOnCurve
  obtain ⟨fv,dvv,duvv,duv,ruvv,ruu⟩ :=
    secondDifferenceRows (c := c) hCD' hV2C hU2C hCD.le he₀ hr₀ ht₀ huPos hvPos hvu huLe hSecond
  refine ⟨e₀,l₀,rv,ru,r₀,d₀,du,dv,cv,ruv,rvv,dl,f₀,e₂,d₃,iV,iU,
    fv,dvv,duvv,duv,ruvv,ruu,?_,?_,hG2.trans ?_⟩
  ·
    rw [← hγ hp]
    exact hG0.trans (by gcongr)
  ·
    rw [← DoubleNull.partialV_congr hGammaEq hp]
    exact hG1.trans (by gcongr)
  ·
    calc
      _ = (CG₂*theta⁻¹^3)*eps/|p.2|^2*|p.1/p.2|^(c^2+4*theta) := by ring
      _ ≤ _ := by gcongr

end CriticalCollapse.FrontierRR
