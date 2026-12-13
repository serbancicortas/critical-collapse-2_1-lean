module

public import CriticalCollapse.Proofs.Remainder.BootPhysicalSize
public import CriticalCollapse.Proofs.Remainder.BootC1Rectangle
public import CriticalCollapse.Proofs.Remainder.BootSeam
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.P66ExtA.SourceApplication
public import CriticalCollapse.Proofs.P66ExtA.Taylor

@[expose] public section
namespace CriticalCollapse.Remainder
open Set P66ExtA Geom LocRi191 C3xCont212

/-- The two terms on the left of A1 ext (EXTE-CLOSE §3.6). -/
noncomputable def outgoingDifferenceEnergy
    (F : ℝ × ℝ → ℝ) (u b v : ℝ) : ℝ :=
  (∫ z in (0:ℝ)..v, (F (u,z))^2)+
    ∫ t in u..b, ∫ z in (0:ℝ)..v, (1/|t|)*(F (t,z))^2

/-- The left-hand side of A2 ext (EXTE-CLOSE §3.6). -/
noncomputable def incomingDifferenceEnergy
    (G : ℝ × ℝ → ℝ) (u b v : ℝ) : ℝ :=
  ∫ t in u..b, |t| *(G (t,v))^2

/-- Graph nodes EXT-BOOT and EXT-C1 (EXTE-CLOSE §§3.0–3.6):
the complete estimates on the existing common width, restricted
from the application development on its full transformed width.
The source predecessor clauses are retained before projection. -/
theorem extBoot_c1_of_inputs
    {q α η Λ CE C CH CP CT CD Cω B0 κ : ℝ}
    (hCE : 0 ≤ CE) (hC : 0 < C) (hCH : 0 < CH) (hκ : 0 < κ)
    (hCD : 0 < CD) (hB0 : 0 < B0)
    (hq : η ≤ q) (hq1 : q ≤ 1) (hη : 0 < η)
    (ht : η < 2-α) (hqa : 1 < q+α) :
    ∃ UB : ℝ, 0 < UB ∧ UB ≤ 1 ∧ ∃ εB : ℝ, 0 < εB ∧ εB ≤ 1 ∧
    ∃ CBoot : ℝ, 0 < CBoot ∧ ∃ KC : ℝ, 0 < KC ∧
    ∀ (δ₁ δ₂ U a a₀ V₀ ε₀ VSharp VFlat r₀ : ℝ)
      (lo loB rIn : ℝ → ℝ) (XB XL : ℝ → ℝ → ℝ × ℝ × ℝ)
      (Ω r φ : ℝ × ℝ → ℝ) (ΩM rM φM : ℝ → ℝ × ℝ → ℝ)
      (pair : ℝ → ℝ → ℝ → ℝ),
    let β := q+1
    let A := max CE (max (4/κ) 1)
    let κJ := 128*A^2
    let KJ := 38*κJ^3*A^4
    let b := Elem.uEps
    let oldS := fun ε => Icc (loB ε) V₀
    let γ := fun ε v => Ω (b ε,v)/derivWithin (fun v => r (b ε,v)) (oldS ε) v
    let FChart := fun ε v => ∫ t in (0:ℝ)..v, (2*|b ε|^q/γ ε t)^(ε*(2-ε))
    let T := fun ε => FChart ε V₀
    let V := fun ε => Function.invFunOn (FChart ε) (oldS ε)
    let D := Ico a₀ (0:ℝ) ×ˢ Icc 0 V₀
    let N := fun ε => Icc a (b ε) ×ˢ Icc (lo ε) 0
    let NB := fun ε => Icc a (b ε) ×ˢ Icc (loB ε) 0
    let K := fun ε => exteriorRectangle a (b ε) (T ε)
    let Q := fun ε => exteriorRectangle a (b ε) VSharp
    let Dev := fun ε => BackwardDevelopment 2 Λ (K ε) (dataR a (b ε) 0 (T ε)) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
    ∀ (hP66App : 0 < ε₀ ∧ 0 < U ∧ U ≤ 1 ∧
    ∀ ε ∈ Ioo 0 ε₀,
      let K := K ε
      ∃ d : Dev ε,
        IsMaximalBackwardDevelopment d ∧ d.domain = K ∧
        IsDoubleNullSolution 2 Λ K d.lapse d.radius d.scalar ∧
        (∀ p ∈ K, 0 < d.radius p) ∧
        (∀ j, ∀ p ∈ K,
          exteriorBootstrapQ K d.lapse d.radius d.scalar (q+1) δ₁ δ₂ (b ε) j p ≤ 1/2) ∧
        (∀ p ∈ K,
        (2 * CH)⁻¹ * |p.1| ^ (q+2) ≤ partialV (K) d.radius p ∧
        partialV (K) d.radius p ≤ 2 * CH * |p.1| ^ (q+2) ∧
        (2 * CH)⁻¹ * |p.1| ≤ d.radius p ∧ d.radius p ≤ 2 * CH * |p.1| ∧
        (2 * CH)⁻¹ ≤ -partialU (K) d.radius p ∧
        -partialU (K) d.radius p ≤ 2 * CH ∧
        (∀ m ∈ Icc (1 : ℕ) 3,
          |((partialV (K))^[m] d.radius) p| ≤
            CP * |p.1| ^ ((m : ℝ)*(q+1)+1)) ∧
        (∀ i ≤ 1,
          |((partialV (K))^[i] d.radius) p -
            ((partialV (K))^[i] d.radius) (p.1,0)| ≤
              CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)+1)) ∧
        (2 * CH)⁻¹ * |p.1| ^ q ≤ d.lapse p ∧ d.lapse p ≤ 2 * CH * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (K))^[j] (fun p => Real.log (d.lapse p))) p| ≤
            CP * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (K))^[j] d.scalar) p| ≤
            CP * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU (K) d.scalar p| ≤ CP * |p.1| ^ (-1 : ℝ) ∧
        (∀ i ≤ 1,
          |partialU (K)
              ((partialV (K))^[i] d.scalar) p -
            partialU (K)
              ((partialV (K))^[i] d.scalar) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)-1)) ∧
        (∀ i ≤ 1,
          |partialU (K)
              ((partialV (K))^[i] d.radius) p -
            partialU (K)
              ((partialV (K))^[i] d.radius) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)))) ∧
        (∀ G, IsCompact G → IsBPast K G → G ⊆ d.domain →
          (∀ j, ∀ p ∈ G,
            exteriorBootstrapQ d.domain d.lapse d.radius d.scalar (q+1) δ₁ δ₂ (b ε) j p ≤ 1) →
          ∀ p ∈ G,
            (2*CH)⁻¹*|b ε| ≤ d.radius p ∧
            (2*CH)⁻¹*|b ε|^(q+2) ≤ partialV d.domain d.radius p ∧ d.lapse p ≤ 2*CH) ∧
        (∀ j, ContinuousOn
          (exteriorBootstrapQ d.domain d.lapse d.radius d.scalar (q+1) δ₁ δ₂ (b ε) j) d.domain) ∧
        (∀ p ∈ d.domain, ∃ M ≥ 0, ∀ z ∈ exteriorRectangle p.1 (b ε) p.2,
          |((partialV d.domain)^[2] (exteriorRenormalized d.domain d.scalar)) z| ≤ M*z.2) ∧
        (IsDoubleNullSolution 3 Λ K d.lapse d.radius d.scalar ∧
          ∀ p ∈ K,
            |((partialV K)^[3] d.scalar) p| ≤ CT*|p.1|^(3*(q+1)) ∧
            |((partialV K)^[3] (fun p => Real.log (d.lapse p))) p| ≤ CT*|p.1|^(3*(q+1)) ∧
            |((partialV K)^[4] d.radius) p| ≤ CT*|p.1|^(4*(q+1)+1) ∧
            |partialU K ((partialV K)^[2] d.scalar) p| ≤ CT*|p.1|^(2*(q+1)-1)) ∧
        (∀ p ∈ K,
          |d.radius p+p.1/2| ≤ C*|p.1|^(q+2) ∧
          |partialU K d.radius p+1/2| ≤ C*|p.1|^(q+1)) ∧
      EqOn d.lapse
        (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
        (dataR a (b ε) 0 (T ε)) ∧
      EqOn d.radius (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
        (dataR a (b ε) 0 (T ε)) ∧
      EqOn d.scalar (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
        (dataR a (b ε) 0 (T ε)) ∧
      IsDoubleNullSolution 3 Λ K d.lapse d.radius d.scalar ∧
      ∀ p ∈ K,
        |d.radius p + p.1/2| ≤ C * |p.1| ^ (q+2) ∧
        |partialU K d.radius p + 1/2| ≤ C * |p.1| ^ (q+1) ∧
        C⁻¹ * |p.1| ^ (q+2) ≤ partialV K d.radius p ∧
        partialV K d.radius p ≤ C * |p.1| ^ (q+2) ∧
        (∀ i ≤ 4, |((partialV K)^[i] d.radius) p| ≤
          C * |p.1| ^ ((i : ℝ)*(q+1)+1)) ∧
        C⁻¹ * |p.1| ^ q ≤ d.lapse p ∧ d.lapse p ≤ C * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV K)^[j] (fun p => Real.log (d.lapse p))) p| ≤
            C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV K)^[j] d.scalar) p| ≤
            C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU K d.scalar p| ≤ C * |p.1| ^ (-1 : ℝ)),
    let d := fun ε (hε : ε ∈ Ioo 0 ε₀) => Classical.choose (hP66App.2.2.2 ε hε)
    ∀ (hCone : a₀ ≤ a ∧ |a₀| ≤ UB)
      (hGeom : ∀ ε ∈ Ioo 0 ε₀, a < b ε ∧ lo ε < 0 ∧ loB ε < 0)
      (hBg : IsDoubleNullSolution 2 Λ D Ω r φ)
      (hMinus : ∀ ε ∈ Ioo 0 ε₀, IsDoubleNullSolution 2 Λ (NB ε) Ω r φ ∧
        IsDoubleNullSolution 2 Λ (N ε) (ΩM ε) (rM ε) (φM ε))
      (hData : ∀ ε ∈ Ioo 0 ε₀, RectangleData 2 a (b ε) 0 (T ε) (XB ε) (XL ε))
      (hPrescription : ∀ ε ∈ Ioo 0 ε₀,
        (∀ u ∈ Icc a (b ε), XB ε u = (rM ε (u,0),Real.log (ΩM ε (u,0)),φM ε (u,0))) ∧
        (∀ v ∈ Icc 0 (T ε), XL ε v =
          (r (b ε,V ε v),-ε*q*(2-ε)*Real.log |b ε|+Real.log (Ω (b ε,V ε v)),
            (1-ε)*φ (b ε,V ε v)))),
    ∀ (hP66Jac :
      ∀ ε ∈ Ioo 0 ε₀,
      let u := b ε
      let X := |u|
      let S := oldS ε
      let F := FChart ε
      let I := Icc (F (loB ε)) (T ε)
      let v := V ε
      let l := fun w => Real.log (γ ε w)
      u ∈ Ico a (0 : ℝ) ∧ ε < ε₀ ∧ F 0 = 0 ∧ F (loB ε) < T ε ∧ F '' S = I ∧
      ContDiffOn ℝ 4 F S ∧ ContDiffOn ℝ 4 v I ∧
      LeftInvOn v F S ∧ RightInvOn v F I ∧ MapsTo v (Icc 0 (T ε)) (Icc 0 V₀) ∧
      κJ⁻¹*V₀ ≤ T ε ∧ T ε ≤ κJ*V₀ ∧
      ContDiffOn ℝ 4 (fun w => r (u,w)) S ∧ ContDiffOn ℝ 3 l S ∧
      ∀ w ∈ Icc 0 (T ε),
        let J := derivWithin v I w
        κJ⁻¹ ≤ 2/A^2 ∧ 2/A^2 ≤ J ∧ J ≤ κJ ∧
        iteratedDerivWithin 2 v I w = ε*(2-ε)*J^2*derivWithin l S (v w) ∧
        |iteratedDerivWithin 2 v I w| ≤ 4*ε*κJ^2*A^2*X^β ∧
        iteratedDerivWithin 3 v I w = ε*(2-ε)*J^3*
          (2*(ε*(2-ε))*(derivWithin l S (v w))^2+iteratedDerivWithin 2 l S (v w)) ∧
        |iteratedDerivWithin 3 v I w| ≤ 22*ε*κJ^3*A^4*X^(2*β)),
    ∀ (_hP66Trans : ∀ ε ∈ Ioo 0 ε₀,
    let W := T ε
    let v := V ε
    let u := b ε
    let shift := -ε*q*(2-ε)*Real.log |u|
    let φL := fun w => (1-ε)*φ (u,v w)
    let ωL := fun w => shift+Real.log (Ω (u,v w))
    let rL := fun w => r (u,v w)
    let CL := 5*KJ^3*CE
    let ψ := P66ExtA.exteriorPsi φL (fun j => iteratedDerivWithin j φL (Icc 0 W) 0)
    ContDiffOn ℝ 3 φL (Icc 0 W) ∧ ContDiffOn ℝ 3 ωL (Icc 0 W) ∧
    ContDiffOn ℝ 4 rL (Icc 0 W) ∧
    ∀ w ∈ Icc 0 W,
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j φL (Icc 0 W) w| ≤ CL*|u|^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j ωL (Icc 0 W) w| ≤ CL*|u|^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j rL (Icc 0 W) w| ≤ CL*|u|^((j : ℝ)*β+1)) ∧
      (κ/4)/κJ*|u|^(β+1) ≤ derivWithin rL (Icc 0 W) w ∧
      derivWithin rL (Icc 0 W) w ≤ κJ*CE*|u|^(β+1) ∧
      iteratedDerivWithin 2 rL (Icc 0 W) w =
        derivWithin ωL (Icc 0 W) w*derivWithin rL (Icc 0 W) w-
          rL w*(derivWithin φL (Icc 0 W) w)^2 ∧
      (|ψ w| ≤ CL*w^3*|u|^(3*β) ∧
        |derivWithin ψ (Icc 0 W) w| ≤ CL*w^2*|u|^(3*β) ∧
        |iteratedDerivWithin 2 ψ (Icc 0 W) w| ≤ CL*w*|u|^(3*β)) ∧
      (∀ j ≤ 1,
        |iteratedDerivWithin j ωL (Icc 0 W) w-iteratedDerivWithin j ωL (Icc 0 W) 0| ≤
          CL*w*|u|^(((j : ℝ)+1)*β)) ∧
      (∀ i ≤ 1,
        |iteratedDerivWithin (i+1) rL (Icc 0 W) w-iteratedDerivWithin (i+1) rL (Icc 0 W) 0| ≤
          CL*w*|u|^(((i : ℝ)+2)*β+1))),
    ∀ (hP51E3Lambda0 :
      let rows := fun p : ℝ × ℝ =>
        CE⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE*|Real.log (-p.1)| ∧
        CE⁻¹*|p.1|^(-1 : ℝ) ≤ |partialU D φ p| ∧
        |partialU D φ p| ≤ CE*|p.1|^(-1 : ℝ) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV D)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |partialU D ((partialV D)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1)-1)) ∧
        |r p+p.1/2| ≤ CE*|p.1|^(q+2) ∧
        |partialU D r p+1/2| ≤ CE*|p.1|^(q+1) ∧
        |partialV D r p-κ/2*|p.1|^(q+2)| ≤ CE*|p.1|^(q+2)*|p.1|^(2-α) ∧
        (∀ i ≤ 4, |((partialV D)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1)+1)) ∧
        (∀ i ≤ 4, |partialU D ((partialV D)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1))) ∧
        CE⁻¹*|p.1|^q ≤ Ω p ∧ Ω p ≤ CE*|p.1|^q ∧
        |partialU D Ω p| ≤ CE*|p.1|^(q-1) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |partialU D ((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤
            CE*|p.1|^((j : ℝ)*(q+1)-1))
      (∀ p ∈ D, rows p) ∧
      (∀ a₁ ∈ Ico a₀ 0, ∀ p ∈ Ico a₁ 0 ×ˢ Icc 0 V₀, rows p) ∧
      (∀ ε : ℝ, 0 < ε → b ε ∈ Ico a₀ 0 → ∀ v ∈ Icc 0 V₀, rows (b ε,v)))
    (hBdNphi : ∀ ε ∈ Ioo 0 ε₀, ∀ u ∈ Icc a (b ε),
      |partialU (N ε) (φM ε) (u,0)-(1-ε)*partialU (NB ε) φ (u,0)| ≤
        CD*ε*|u|^(1-α-η) ∧
      ∀ v ∈ Icc (loB ε) 0,
        |partialU (N ε) (φM ε) (u,pair ε u v)-
          (1-ε)*partialU (NB ε) φ (u,v)| ≤ CD*ε*|u|^(1-α-η))
    (hRM61omega :
      (∀ ε ∈ Ioo 0 ε₀, ∀ u ∈ Icc a (b ε),
        |Real.log (ΩM ε (u,0))-Real.log (Ω (u,0))| ≤
          Cω*ε*(1+Real.log (1/|u|)) ∧
        Cω*ε*(1+Real.log (1/|u|)) ≤ B0*ε*|u|^(-η)) ∧
      ∀ ε ∈ Ioo 0 ε₀, ∀ u ∈ Icc a (b ε), ∀ E e : ℝ,
        ε*q*(2-ε)*Real.log |b ε|+
          ε*(2-ε)*(q*Real.log (|u|/|b ε|)+E)+e =
        ε*q*(2-ε)*Real.log |u|+ε*(2-ε)*E+e)
    (hBdGbar : ∀ ε ∈ Ioo 0 ε₀, ∀ u ∈ Icc a (b ε),
      |Gt36.bondiGammabar (N ε) (rM ε) (u,0)-Gt36.bondiGammabar (NB ε) r (u,0)| ≤
        CD*ε*|u|^(2-η) ∧
      ∀ v ∈ Icc (loB ε) 0,
        |Gt36.bondiGammabar (N ε) (rM ε) (u,pair ε u v)-
          Gt36.bondiGammabar (NB ε) r (u,v)| ≤ CD*ε*|u|^(2-η))
    (hExtRect :
      (∀ ε ∈ Ioo 0 ε₀, ∀ W : ℝ, 0 < W → W ≤ min 1 V₀ → W < T ε →
        (exteriorRectangle a (b ε) W ⊆ D ∩ K ε) ∧
        MapsTo (V ε) (Icc 0 W) (Icc 0 V₀) ∧
        ∀ w ∈ Icc 0 W, ∃! v, v ∈ Icc 0 V₀ ∧ FChart ε v = w) ∧
      0 < VSharp ∧ VSharp ≤ min 1 V₀ ∧
      VFlat = VSharp/2 ∧ r₀ = r (a₀,VFlat) ∧
      (∀ u₁ : ℝ, rIn u₁ = r (u₁,VFlat)) ∧
      ∀ ε ∈ Ioo 0 ε₀, 2*VSharp ≤ T ε ∧ VSharp < T ε ∧
        (Q ε ⊆ D ∩ K ε) ∧ MapsTo (V ε) (Icc 0 VSharp) (Icc 0 V₀)),
    ∀ (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀), ε < εB →
    ∃ de : Dev ε, de = d ε hε ∧ IsMaximalBackwardDevelopment de ∧ de.domain = K ε ∧
    let F : ℝ × ℝ → ℝ := fun p => partialV (K ε) de.scalar p-(1-ε)*partialV D φ p
    let G : ℝ × ℝ → ℝ := fun p => partialU (K ε) de.scalar p-(1-ε)*partialU D φ p
    let R : ℝ × ℝ → ℝ := fun p => partialV (K ε) de.radius p-partialV D r p
    (∀ p ∈ Q ε,
      |F p| ≤ CBoot*ε*|p.1|^(q+1-η) ∧ |G p| ≤ CBoot*ε*|p.1|^(1-α-η) ∧
      |Real.log (de.lapse p)-Real.log (Ω p)| ≤ CBoot*ε*|p.1|^(-η) ∧ |R p| ≤ CBoot*ε*|p.1|^(q+2-η)) ∧
    ∀ loss : ℝ, loss = η ∨ loss = 2*η → ∀ p ∈ Q ε,
      outgoingDifferenceEnergy F p.1 (b ε) p.2 ≤ CBoot*(ε*ε)*Real.rpow |p.1| (2*(q+1-loss)) ∧
      incomingDifferenceEnergy G p.1 (b ε) p.2 ≤ CBoot*(ε*ε)*Real.rpow |p.1| (2*(2-α-loss)) ∧
      |de.lapse p-Ω p| ≤ CBoot*ε*|p.1|^(q-loss) ∧ |R p| ≤ CBoot*ε*|p.1|^(q+2-loss) ∧
      |de.radius p-r p| ≤ KC*ε*|p.1|^(q+2-loss) ∧
      |partialU (K ε) de.radius p-partialU D r p| ≤
        KC*ε*(|p.1|^(2-loss)+p.2*|p.1|^(q+1-loss)) ∧
      |G p| ≤ KC*ε*|p.1|^(1-α-loss) ∧ |F p| ≤ KC*ε*|p.1|^(q+1-loss) := by
  obtain ⟨US,hUS,hUS1,S,hS,HS⟩ := exterior_boot_restrict_size (Λ := Λ)
    (hη.le.trans hq) (by linarith only [ht,hη] : α < 2) hCE hC hCH hκ
  obtain ⟨UC,hUC,hUC1,εB,hεB,hεB1,CBoot,hCBoot,KC,hKC,HB⟩ :=
    exterior_boot_c1_rectangle q α η S CD B0 Λ hq hq1 hη ht hqa hS hCD hB0
  refine ⟨min US UC,lt_min hUS hUC,(min_le_left _ _).trans hUS1,εB,hεB,hεB1,
    CBoot,hCBoot,KC,hKC,?_⟩
  intro δ₁ δ₂ U a a₀ V₀ ε₀ VSharp VFlat r₀ lo loB rIn XB XL Ω r φ ΩM rM φM pair
    β A κJ KJ b oldS γ FChart T V D N NB K Q Dev hP66App d hCone hGeom hBg hMinus
    hData hPrescription hP66Jac hP66Trans hP51E3Lambda0 hBdNphi hRM61omega hBdGbar
    hExtRect ε hε hεB'
  let de : Dev ε := d ε hε
  have hProps := Classical.choose_spec (hP66App.2.2.2 ε hε)
  change IsMaximalBackwardDevelopment de ∧ _ at hProps
  obtain ⟨hMax,hDomain,he,hpos,hA,hP,hBS,hN,hRate,hTop,hAsym,hDataΩ,hDataR,hDataφ,hSol3,hSize⟩ := hProps
  obtain ⟨hab,hlo,hloB⟩ := hGeom ε hε
  have hb : b ε < 0 := Elem.uEps_neg hε.1
  have hW : VSharp ∈ Ioc (0:ℝ) 1 :=
    ⟨hExtRect.2.1,hExtRect.2.2.1.trans (min_le_left _ _)⟩
  obtain ⟨_,hWT,hSub,_⟩ := hExtRect.2.2.2.2.2.2 ε hε
  have hD : Q ε ⊆ D := fun p hp => (hSub hp).1
  have hK : Q ε ⊆ K ε := fun p hp => (hSub hp).2
  have haU : |a| ≤ min US UC := by
    have h0 : a₀ < 0 := hCone.1.trans_lt (hab.trans hb)
    rw [abs_of_neg (hab.trans hb)]
    exact (neg_le_neg hCone.1).trans (by simpa only [abs_of_neg h0] using hCone.2)
  have HBsize : ∀ p ∈ Q ε,
      |r p+p.1/2| ≤ CE*|p.1|^(q+2) ∧
      |partialV D r p-κ/2*|p.1|^(q+2)| ≤ CE*|p.1|^(q+2)*|p.1|^(2-α) ∧
      |r p| ≤ CE*|p.1| ∧ |partialU D r p| ≤ CE ∧
      |partialV D r p| ≤ CE*|p.1|^(q+2) ∧ Ω p ≤ CE*|p.1|^q ∧
      |partialU D φ p| ≤ CE*|p.1|^(-1:ℝ) ∧ |partialV D φ p| ≤ CE*|p.1|^(q+1) ∧
      |partialV D (fun p => Real.log (Ω p)) p| ≤ CE*|p.1|^(q+1) := by
    intro p hp
    obtain ⟨_,_,_,hfu,hfv,_,hr,_,hrV,hri,hrui,_,hΩ,_,hlv,_⟩ :=
      hP51E3Lambda0.1 p (hD hp)
    refine ⟨hr,hrV,?_,?_,?_,hΩ,hfu,?_,?_⟩
    · simpa using hri 0 (by norm_num)
    · simpa using hrui 0 (by norm_num)
    · simpa only [Function.iterate_one,Nat.cast_one,one_mul,show q+1+1 = q+2 by ring] using hri 1 (by norm_num)
    · simpa using hfv 1 (by norm_num)
    · simpa using hlv 1 (by norm_num)
  have HEsize : ∀ p ∈ Q ε,
      (2*CH)⁻¹*|p.1| ≤ de.radius p ∧ de.radius p ≤ 2*CH*|p.1| ∧
      (2*CH)⁻¹ ≤ -partialU (K ε) de.radius p ∧ -partialU (K ε) de.radius p ≤ 2*CH ∧
      C⁻¹*|p.1|^(q+2) ≤ partialV (K ε) de.radius p ∧ partialV (K ε) de.radius p ≤ C*|p.1|^(q+2) ∧
      de.lapse p ≤ C*|p.1|^q ∧
      |partialU (K ε) de.scalar p| ≤ C*|p.1|^(-1:ℝ) ∧
      |partialV (K ε) de.scalar p| ≤ C*|p.1|^(q+1) ∧
      |partialV (K ε) (fun p => Real.log (de.lapse p)) p| ≤ C*|p.1|^(q+1) := by
    intro p hp
    obtain ⟨_,_,hrL,hrH,huL,huH,_⟩ := hP p (hK hp)
    obtain ⟨_,_,hvL,hvH,_,_,hΩ,hlog,hv,hu⟩ := hSize p (hK hp)
    have hV := hv 1 (by norm_num)
    have hL := hlog 1 (by norm_num)
    simp only [Function.iterate_one,Nat.cast_one,one_mul] at hV hL
    exact ⟨hrL,hrH,huL,huH,hvL,hvH,hΩ,hu,hV,hL⟩
  obtain ⟨hsB,hsE,hsize⟩ := HS hab hb hW.1 (haU.trans (min_le_left _ _))
    hBg he hD hK HBsize HEsize
  have edge (u : ℝ) (hu : u ∈ Icc a (b ε)) :
      rectangleDatum (b ε) (XB ε) (XL ε) (u,0) = XB ε u := by
    by_cases hEq : u = b ε
    · subst u
      simpa [rectangleDatum] using (hData ε hε).corner.symm
    · simp [rectangleDatum,hEq]
  have htrace (u : ℝ) (hu : u ∈ Icc a (b ε)) :
      de.lapse (u,0) = ΩM ε (u,0) ∧ de.radius (u,0) = rM ε (u,0) ∧
      de.scalar (u,0) = φM ε (u,0) := by
    have hp : (u,0) ∈ dataR a (b ε) 0 (T ε) := Or.inr ⟨hu,rfl⟩
    have H := (edge u hu).trans ((hPrescription ε hε).1 u hu)
    have hΩM : 0 < ΩM ε (u,0) := (hMinus ε hε).2.2.2.2.2.2.1 _ ⟨hu,hlo.le,le_rfl⟩
    refine ⟨?_,?_,?_⟩
    · rw [hDataΩ hp]
      change Real.exp ((rectangleDatum (b ε) (XB ε) (XL ε) (u,0)).2.1) = ΩM ε (u,0)
      rw [H]
      exact Real.exp_log hΩM
    · exact (hDataR hp).trans (congrArg Prod.fst H)
    · exact (hDataφ hp).trans (congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) H)
  have hT : 0 ≤ T ε := hW.1.le.trans hWT.le
  have hVzero : V ε 0 = 0 := by
    obtain ⟨_,_,hOrigin,_,_,_,_,hLeft,_⟩ := hP66Jac ε hε
    have hv₀ : 0 ≤ V₀ := hW.1.le.trans (hExtRect.2.2.1.trans (min_le_right _ _))
    have H := hLeft (show (0:ℝ) ∈ oldS ε from ⟨hloB.le,hv₀⟩)
    change FChart ε 0 = 0 at hOrigin
    change V ε (FChart ε 0) = 0 at H
    rwa [hOrigin] at H
  have hcorner : de.radius (b ε,0) = r (b ε,0) := by
    have hp : (b ε,0) ∈ dataR a (b ε) 0 (T ε) := Or.inl ⟨rfl,le_rfl,hT⟩
    rw [hDataR hp]
    change (rectangleDatum (b ε) (XB ε) (XL ε) (b ε,0)).1 = _
    simp [rectangleDatum,(hPrescription ε hε).2 0 ⟨le_rfl,hT⟩,hVzero]
  have hzero := exterior_boot_incoming_trace hab hW.1.le hlo.le hloB.le
    hsB hsE (hMinus ε hε).1 (hMinus ε hε).2
    (fun u hu => ⟨rfl,rfl,rfl,htrace u hu⟩)
    (fun u hu => ⟨(hBdNphi ε hε u hu).1,(hBdGbar ε hε u hu).1,
      (hRM61omega.1 ε hε u hu).1.trans (hRM61omega.1 ε hε u hu).2⟩)
  obtain ⟨HP,HE,HC⟩ := HB hab hb (haU.trans (min_le_right _ _)) hW ⟨hε.1,hεB'⟩
    (Elem.bn01_abs_rpow_neg_two_eps hε.1) hsB hsE hsize hcorner hzero
  refine ⟨de,rfl,hMax,hDomain,?_⟩
  intro F G R
  let f := fun p => partialV (Q ε) de.scalar p-(1-ε)*partialV (Q ε) φ p
  let g := fun p => partialU (Q ε) de.scalar p-(1-ε)*partialU (Q ε) φ p
  let rv := fun p => partialV (Q ε) de.radius p-partialV (Q ε) r p
  have hQ : UniqueDiffOn ℝ (Q ε) := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW.1)
  have eU {B : Set (ℝ × ℝ)} (hB : Q ε ⊆ B) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ B)
      {p : ℝ × ℝ} (hp : p ∈ Q ε) : partialU (Q ε) ψ p = partialU B ψ p :=
    Model2.partialU_subset hB hQ hp (hψ.differentiableOn one_ne_zero _ (hB hp))
  have eV {B : Set (ℝ × ℝ)} (hB : Q ε ⊆ B) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ B)
      {p : ℝ × ℝ} (hp : p ∈ Q ε) : partialV (Q ε) ψ p = partialV B ψ p :=
    Model2.partialV_subset hB hQ hp (hψ.differentiableOn one_ne_zero _ (hB hp))
  have ef : EqOn f F (Q ε) := fun p hp => by
    dsimp only [f,F]
    rw [eV hK (he.2.2.2.2.1.of_le (by norm_num)) hp,eV hD (hBg.2.2.2.2.1.of_le (by norm_num)) hp]
  have eg : EqOn g G (Q ε) := fun p hp => by
    dsimp only [g,G]
    rw [eU hK (he.2.2.2.2.1.of_le (by norm_num)) hp,eU hD (hBg.2.2.2.2.1.of_le (by norm_num)) hp]
  have er : EqOn rv R (Q ε) := fun p hp => by
    dsimp only [rv,R]
    rw [eV hK (he.2.2.2.1.of_le (by norm_num)) hp,eV hD (hBg.2.2.2.1.of_le (by norm_num)) hp]
  refine ⟨?_,?_⟩
  · intro p hp
    have H := HP p hp
    change |f p| ≤ _ ∧ |g p| ≤ _ ∧ _ ∧ |rv p| ≤ _ at H
    simpa only [ef hp,eg hp,er hp] using H
  · intro loss hLoss p hp
    have hf₁ : (∫ v in (0:ℝ)..p.2, (f (p.1,v))^2) = ∫ v in (0:ℝ)..p.2, (F (p.1,v))^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hp.2.1]
      intro v hv
      have hz : (p.1,v) ∈ Q ε := ⟨hp.1,hv.1,hv.2.trans hp.2.2⟩
      simp only [ef hz]
    have hf₂ : (∫ u in p.1..b ε, ∫ v in (0:ℝ)..p.2, (1/|u|)*(f (u,v))^2) =
        ∫ u in p.1..b ε, ∫ v in (0:ℝ)..p.2, (1/|u|)*(F (u,v))^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hp.1.2]
      intro u hu
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hp.2.1]
      intro v hv
      have hz : (u,v) ∈ Q ε := ⟨⟨hp.1.1.trans hu.1,hu.2⟩,hv.1,hv.2.trans hp.2.2⟩
      simp only [ef hz]
    have hg : (∫ u in p.1..b ε, |u| *(g (u,p.2))^2) =
        ∫ u in p.1..b ε, |u| *(G (u,p.2))^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hp.1.2]
      intro u hu
      have hz : (u,p.2) ∈ Q ε := ⟨⟨hp.1.1.trans hu.1,hu.2⟩,hp.2⟩
      simp only [eg hz]
    have H := HE p hp
    change (let B1 := (∫ v in (0:ℝ)..p.2, (f (p.1,v))^2)+
              ∫ u in p.1..b ε, ∫ v in (0:ℝ)..p.2, (1/|u|)*(f (u,v))^2
            let B2 := ∫ u in p.1..b ε, |u| *(g (u,p.2))^2
            B1 ≤ _ ∧ B2 ≤ _ ∧ _ ∧ |rv p| ≤ _ ∧ B1 ≤ _ ∧ B2 ≤ _ ∧ _ ∧ |rv p| ≤ _) at H
    dsimp only at H
    rw [hf₁,hf₂,hg,er hp,pow_two ε] at H
    obtain ⟨he1,he2,he3,he4,he5,he6,he7,he8⟩ := H
    have J := HC p hp
    have eu := eU hK (he.2.2.2.1.of_le (by norm_num)) hp
    have eb := eU hD (hBg.2.2.2.1.of_le (by norm_num)) hp
    change (|de.radius p-r p| ≤ _ ∧ |partialU (Q ε) de.radius p-partialU (Q ε) r p| ≤ _ ∧
        |g p| ≤ _ ∧ |f p| ≤ _) ∧
      (|de.radius p-r p| ≤ _ ∧ |partialU (Q ε) de.radius p-partialU (Q ε) r p| ≤ _ ∧
        |g p| ≤ _ ∧ |f p| ≤ _) at J
    rw [eu,eb,eg hp,ef hp] at J
    rcases hLoss with rfl | rfl
    · exact ⟨he1,he2,he3,he4,J.1⟩
    · exact ⟨he5,he6,he7,he8,J.2⟩

end CriticalCollapse.Remainder
