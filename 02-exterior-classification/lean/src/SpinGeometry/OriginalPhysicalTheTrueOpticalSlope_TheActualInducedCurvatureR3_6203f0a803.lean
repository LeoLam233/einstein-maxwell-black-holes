import integration_tod3.RestActualHigherNativeCalculus
import integration_tod3.SpinActualSpatialAtlasScalar
import TOD2_NORM_SPATIAL_CHRISTOFFEL_DERIV_R5

/-! In the actual optical metric h=a-[c(dv+θ)]², the unpriced third
derivatives of the same height cancel in the alternating connection
jet defining curvature. Thus a true bounded two-jet of v suffices
for this geometric Dirac price. No other height or metric is used. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Matrix Tod4 SpinClifford RestHarmonic
open SpatialChartCovariance PairedGeometry SwitchedFlux
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

private theorem optical_three_abs_sum (u : Ix3→ℝ) (C : ℝ) (p : ∀ i,|u i|≤C) :
    |∑ i,u i|≤3*C := by
  calc
    |∑ i,u i|≤∑ i,|u i| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ _i : Ix3,C := Finset.sum_le_sum (fun i _=>p i)
    _=3*C := by simp [Finset.sum_const,nsmul_eq_mul]

private abbrev opticalD (i : Ix3) (u : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  normCutSpatialPartial u x i

private abbrev opticalD2 (i j : Ix3) (u : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  opticalD i (opticalD j u) x

private theorem opticalD_add (i : Ix3) (u v : SpaceModel→ℝ) (x : SpaceModel)
    (du : DifferentiableAt ℝ u x) (dv : DifferentiableAt ℝ v x) :
    opticalD i (fun y=>u y+v y) x=opticalD i u x+opticalD i v x := by
  unfold opticalD normCutSpatialPartial
  change fderiv ℝ (u+v) x (endUnitAxis i)=_
  rw [(du.hasFDerivAt.add dv.hasFDerivAt).fderiv,ContinuousLinearMap.add_apply]

private theorem opticalD_sub (i : Ix3) (u v : SpaceModel→ℝ) (x : SpaceModel)
    (du : DifferentiableAt ℝ u x) (dv : DifferentiableAt ℝ v x) :
    opticalD i (fun y=>u y-v y) x=opticalD i u x-opticalD i v x := by
  unfold opticalD normCutSpatialPartial
  change fderiv ℝ (u-v) x (endUnitAxis i)=_
  rw [(du.hasFDerivAt.sub dv.hasFDerivAt).fderiv,ContinuousLinearMap.sub_apply]

private theorem opticalD_mul (i : Ix3) (u v : SpaceModel→ℝ) (x : SpaceModel)
    (du : DifferentiableAt ℝ u x) (dv : DifferentiableAt ℝ v x) :
    opticalD i (fun y=>u y*v y) x=opticalD i u x*v x+u x*opticalD i v x :=
  rest_actual_coordinate_direction_product u v x (endUnitAxis i) du dv

def actualPhysicalOpticalCurvatureTwoJetPrice (K : ℝ) : ℝ :=
  let A := K+2*K^2
  let B := 9*K^2*A
  let C := K+2*K^2+8*K^3
  let L := (9/2:ℝ)*K*A
  let N := (3/2:ℝ)*(6*B*A+4*K*C)+6*L^2
  27*N*K

set_option maxHeartbeats 12000000 in
theorem the_same_actual_induced_optical_graph_with_its_original_nonconstant_slope_factor_pays_full_scalar_curvature_from_the_two_height_jets
    (a : SpatialCov2) (θ : SpaceModel→V3) (v c : SpaceModel→ℝ)
    (O : Set SpaceModel) (oo : IsOpen O)
    (as : ∀i j,ContDiffOn ℝ ∞ (fun y=>a y i j) O)
    (ts : ∀i,ContDiffOn ℝ ∞ (fun y=>θ y i) O)
    (vs : ContDiffOn ℝ ∞ v O) (cs : ContDiffOn ℝ ∞ c O) :
    let ξ := fun (j : Ix3) (y : SpaceModel)=>opticalD j v y+θ y j
    let b := fun (j : Ix3) (y : SpaceModel)=>c y*ξ j y
    let h : SpatialCov2 := fun y i j=>a y i j-b i y*b j y
    (∀x∈O,∀i j,h x i j=h x j i) →
    (∀x∈O,∀u : Tangent,u≠0→0<spinPhysicalQuadratic (h x) u) →
    ∀(K : ℝ),0≤K→
    (∀x∈O,∀i j,|((h x)⁻¹) i j|≤K) →
    (∀x∈O,∀i j k,|opticalD k (fun y=>a y i j) x|≤K ∧
      ∀l,|opticalD2 l k (fun y=>a y i j) x|≤K) →
    (∀x∈O,∀i,|b i x|≤K ∧ ∀j,|opticalD j (b i) x|≤K) →
    (∀x∈O,|c x|≤K ∧ ∀j,|opticalD j c x|≤K ∧ ∀l,|opticalD2 l j c x|≤K) →
    (∀x∈O,∀i,|ξ i x|≤K ∧ ∀j,|opticalD j (ξ i) x|≤K ∧
      ∀l,|opticalD2 l j (fun y=>θ y i) x|≤K) →
    ∀x∈O,|actualNativeFullScalarCurvature h x|≤actualPhysicalOpticalCurvatureTwoJetPrice K := by
  intro ξ b h sy hp K K0 inv aB low cb ξb
  have dr {u : SpaceModel→ℝ} (us : ContDiffOn ℝ ∞ u O) (i : Ix3) :
      ContDiffOn ℝ ∞ (opticalD i u) O := rest_actual_axis_ContDiffOn_all O oo u us i
  have ξs (i : Ix3) : ContDiffOn ℝ ∞ (ξ i) O := (dr vs i).add (ts i)
  have bs (i : Ix3) : ContDiffOn ℝ ∞ (b i) O := cs.mul (ξs i)
  have hs (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>h y i j) O :=
    (as i j).sub ((bs i).mul (bs j))
  let A := K+2*K^2
  let B := 9*K^2*A
  let C := K+2*K^2+8*K^3
  let L := (9/2:ℝ)*K*A
  let N := (3/2:ℝ)*(6*B*A+4*K*C)+6*L^2
  have A0 : 0≤A := by dsimp only [A];positivity
  have B0 : 0≤B := by dsimp only [B];positivity
  have C0 : 0≤C := by dsimp only [C];positivity
  have L0 : 0≤L := by dsimp only [L];positivity
  have N0 : 0≤N := by dsimp only [N];positivity
  intro x hx
  change |actualNativeFullScalarCurvature h x|≤27*N*K
  have reg {f : SpaceModel→ℝ} (fs : ContDiffOn ℝ ∞ f O) : DifferentiableAt ℝ f x :=
    (fs.contDiffAt (oo.mem_nhds hx)).differentiableAt (by simp)
  have hyD (i j k : Ix3) :
      opticalD k (fun y=>h y i j) x=
        opticalD k (fun y=>a y i j) x-(opticalD k (b i) x*b j x+b i x*opticalD k (b j) x) := by
    change opticalD k (fun y=>a y i j-b i y*b j y) x=_
    rw [opticalD_sub _ _ _ _ (reg (as i j)) (reg ((bs i).mul (bs j))),
      opticalD_mul _ _ _ _ (reg (bs i)) (reg (bs j))]
  have hyDall (y : SpaceModel) (hy : y∈O) (i j k : Ix3) :
      opticalD k (fun z=>h z i j) y=
        opticalD k (fun z=>a z i j) y-(opticalD k (b i) y*b j y+b i y*opticalD k (b j) y) := by
    have rr {f : SpaceModel→ℝ} (fs : ContDiffOn ℝ ∞ f O) : DifferentiableAt ℝ f y :=
      (fs.contDiffAt (oo.mem_nhds hy)).differentiableAt (by simp)
    change opticalD k (fun z=>a z i j-b i z*b j z) y=_
    rw [opticalD_sub _ _ _ _ (rr (as i j)) (rr ((bs i).mul (bs j))),
      opticalD_mul _ _ _ _ (rr (bs i)) (rr (bs j))]
  have step1 (i j k : Ix3) : |opticalD k (fun y=>h y i j) x|≤A := by
    rw [hyD]
    apply (abs_sub _ _).trans
    apply (add_le_add (aB x hx i j k).1 (abs_add_le _ _)).trans
    have fi : |opticalD k (b i) x*b j x|≤K*K := by
      rw [abs_mul]
      exact mul_le_mul ((low x hx i).2 k) (low x hx j).1 (abs_nonneg _) K0
    have fj : |b i x*opticalD k (b j) x|≤K*K := by
      rw [abs_mul]
      exact mul_le_mul (low x hx i).1 ((low x hx j).2 k) (abs_nonneg _) K0
    dsimp only [A]
    nlinarith only [fi,fj]
  let V := fun i j k=>c x*opticalD2 i j (opticalD k v) x
  have s12 (i j k : Ix3) : V i j k=V j i k :=
    congrArg (fun z : ℝ=>c x*z) (rest_actual_graphHessian_symmetric_at (opticalD k v) x
      (((dr vs k).contDiffAt (oo.mem_nhds hx)).of_le (by simp)) i j)
  have s23 (i j k : Ix3) : V i j k=V i k j := by
    have E : opticalD j (opticalD k v)=ᶠ[𝓝 x] opticalD k (opticalD j v) :=
      (oo.eventually_mem hx).mono (fun y hy=>rest_actual_graphHessian_symmetric_at v y
        ((vs.contDiffAt (oo.mem_nhds hy)).of_le (by simp)) j k)
    exact congrArg (fun T : SpaceModel→L[ℝ]ℝ=>c x*T (endUnitAxis i)) (E.fderiv_eq (𝕜:=ℝ))
  have s13 (i j k : Ix3) : V i j k=V k j i :=
    (s12 i j k).trans ((s23 j i k).trans (s12 j k i))
  have dξ2 (i j k : Ix3) :
      opticalD2 i j (ξ k) x=opticalD2 i j (opticalD k v) x+opticalD2 i j (fun y=>θ y k) x := by
    have E : opticalD j (ξ k)=ᶠ[𝓝 x] (fun y=>opticalD j (opticalD k v) y+opticalD j (fun z=>θ z k) y) :=
      (oo.eventually_mem hx).mono (fun y hy=>opticalD_add j _ _ y
        ((dr vs k).contDiffAt (oo.mem_nhds hy) |>.differentiableAt (by simp))
        ((ts k).contDiffAt (oo.mem_nhds hy) |>.differentiableAt (by simp)))
    change opticalD i (opticalD j (ξ k)) x=_
    rw [show opticalD i (opticalD j (ξ k)) x=opticalD i
      (fun y=>opticalD j (opticalD k v) y+opticalD j (fun z=>θ z k) y) x
        from congrArg (fun A : SpaceModel→L[ℝ]ℝ=>A (endUnitAxis i)) (E.fderiv_eq (𝕜:=ℝ))]
    exact opticalD_add i _ _ _ (reg (dr (dr vs k) j)) (reg (dr (ts k) j))
  let S := fun i j k=>
    opticalD2 i j c x*ξ k x+opticalD j c x*opticalD i (ξ k) x+
      (opticalD i c x*opticalD j (ξ k) x+c x*opticalD2 i j (fun y=>θ y k) x)
  have db2 (i j k : Ix3) :
      opticalD2 i j (b k) x=V i j k+S i j k := by
    have E : opticalD j (b k)=ᶠ[𝓝 x]
        (fun y=>opticalD j c y*ξ k y+c y*opticalD j (ξ k) y) :=
      (oo.eventually_mem hx).mono (fun y hy=>opticalD_mul j _ _ y
        ((cs.contDiffAt (oo.mem_nhds hy)).differentiableAt (by simp))
        (((ξs k).contDiffAt (oo.mem_nhds hy)).differentiableAt (by simp)))
    change opticalD i (opticalD j (b k)) x=_
    rw [show opticalD i (opticalD j (b k)) x=opticalD i
        (fun y=>opticalD j c y*ξ k y+c y*opticalD j (ξ k) y) x
      from congrArg (fun T : SpaceModel→L[ℝ]ℝ=>T (endUnitAxis i)) (E.fderiv_eq (𝕜:=ℝ)),
      opticalD_add _ _ _ _ (reg ((dr cs j).mul (ξs k))) (reg (cs.mul (dr (ξs k) j))),
      opticalD_mul _ _ _ _ (reg (dr cs j)) (reg (ξs k)),
      opticalD_mul _ _ _ _ (reg cs) (reg (dr (ξs k) j))]
    change opticalD2 i j c x*ξ k x+opticalD j c x*opticalD i (ξ k) x+
      (opticalD i c x*opticalD j (ξ k) x+c x*opticalD2 i j (ξ k) x)=_
    rw [dξ2]
    dsimp only [V,S]
    ring
  have mprod (r s : ℝ) (hr : |r|≤K) (hs : |s|≤K) : |r*s|≤K*K := by
    rw [abs_mul]
    exact mul_le_mul hr hs (abs_nonneg _) K0
  have sB (i j k : Ix3) : |S i j k|≤4*K^2 := by
    have a := mprod _ _ (((cb x hx).2 j).2 i) (ξb x hx k).1
    have b := mprod _ _ ((cb x hx).2 j).1 ((ξb x hx k).2 i).1
    have c₁ := mprod _ _ ((cb x hx).2 i).1 ((ξb x hx k).2 j).1
    have d := mprod _ _ (cb x hx).1 (((ξb x hx k).2 j).2 i)
    change |opticalD2 i j c x*ξ k x+opticalD j c x*opticalD i (ξ k) x+
      (opticalD i c x*opticalD j (ξ k) x+c x*opticalD2 i j (fun y=>θ y k) x)|≤_
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a b))
      ((abs_add_le _ _).trans (add_le_add c₁ d)))).trans_eq (by ring)
  let Q := fun i j k l =>
    opticalD2 i j (fun y=>a y k l) x-
      (S i j k*b l x+
        opticalD j (b k) x*opticalD i (b l) x+
        opticalD i (b k) x*opticalD j (b l) x+
        b k x*S i j l)
  have q2 (i j k l : Ix3) : opticalD2 i j (fun y=>h y k l) x=
      Q i j k l-(V i j k*b l x+b k x*V i j l) := by
    have germ : opticalD j (fun y=>h y k l)=ᶠ[𝓝 x]
        (fun y=>opticalD j (fun z=>a z k l) y-
          (opticalD j (b k) y*b l y+b k y*opticalD j (b l) y)) :=
      (oo.eventually_mem hx).mono (fun y hy=>hyDall y hy k l j)
    change opticalD i (opticalD j (fun y=>h y k l)) x=_
    rw [show opticalD i (opticalD j (fun y=>h y k l)) x=opticalD i
        (fun y=>opticalD j (fun z=>a z k l) y-(opticalD j (b k) y*b l y+b k y*opticalD j (b l) y)) x
      from congrArg (fun D : SpaceModel→L[ℝ]ℝ=>D (endUnitAxis i)) (germ.fderiv_eq (𝕜:=ℝ))]
    have bu := dr (bs k) j
    have bw := dr (bs l) j
    rw [opticalD_sub _ _ _ _ (reg (dr (as k l) j)) (reg ((bu.mul (bs l)).add ((bs k).mul bw))),
      opticalD_add _ _ _ _ (reg (bu.mul (bs l))) (reg ((bs k).mul bw)),
      opticalD_mul _ _ _ _ (reg bu) (reg (bs l)),opticalD_mul _ _ _ _ (reg (bs k)) (reg bw)]
    change opticalD2 i j (fun y=>a y k l) x-
      (opticalD2 i j (b k) x*b l x+opticalD j (b k) x*opticalD i (b l) x+
        (opticalD i (b k) x*opticalD j (b l) x+b k x*opticalD2 i j (b l) x))=_
    rw [db2,db2]
    dsimp only [Q]
    ring
  have qB (i j k l : Ix3) : |Q i j k l|≤C := by
    have a₁ : |S i j k*b l x|≤4*K^2*K := by
      rw [abs_mul]
      exact mul_le_mul (sB i j k) (low x hx l).1 (abs_nonneg _) (by positivity)
    have a₂ := mprod _ _ ((low x hx k).2 j) ((low x hx l).2 i)
    have a₃ := mprod _ _ ((low x hx k).2 i) ((low x hx l).2 j)
    have a₄ : |b k x*S i j l|≤K*(4*K^2) := by
      rw [abs_mul]
      exact mul_le_mul (low x hx k).1 (sB i j l) (abs_nonneg _) K0
    dsimp only [Q,C]
    apply (abs_sub _ _).trans
    apply (add_le_add ((aB x hx k l j).2 i) (abs_add_le _ _)).trans
    have z1 := (abs_add_le (S i j k*b l x)
      (opticalD j (b k) x*opticalD i (b l) x)).trans (add_le_add a₁ a₂)
    have z2 := (abs_add_le (S i j k*b l x+opticalD j (b k) x*opticalD i (b l) x)
      (opticalD i (b k) x*opticalD j (b l) x)).trans (add_le_add z1 a₃)
    nlinarith only [z2,a₄]
  have alternates (i j k l : Ix3) :
      normCutGammaNumDiff h x (endUnitAxis i) j k l-
      normCutGammaNumDiff h x (endUnitAxis j) i k l=
      Q i k j l-Q i l j k-Q j k i l+Q j l i k := by
    have swap : opticalD2 i j (fun y=>h y k l) x=opticalD2 j i (fun y=>h y k l) x :=
      rest_actual_graphHessian_symmetric_at _ _ (((hs k l).contDiffAt (oo.mem_nhds hx)).of_le (by simp)) i j
    change (opticalD2 i j (fun y=>h y k l) x+opticalD2 i k (fun y=>h y j l) x-
      opticalD2 i l (fun y=>h y j k) x)-
      (opticalD2 j i (fun y=>h y k l) x+opticalD2 j k (fun y=>h y i l) x-
      opticalD2 j l (fun y=>h y i k) x)=_
    rw [swap]
    simp only [q2]
    rw [s13 i k j,s23 i k l,s13 i l j,s23 j k l]
    ring
  have altB (i j k l : Ix3) :
      |normCutGammaNumDiff h x (endUnitAxis i) j k l-
      normCutGammaNumDiff h x (endUnitAxis j) i k l|≤4*C := by
    rw [alternates]
    apply (abs_add_le _ _).trans
    have z := (abs_sub (Q i k j l-Q i l j k) (Q j k i l)).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add (qB i k j l) (qB i l j k))) (qB j k i l))
    linarith only [z,qB j l i k]
  have unit (y : SpaceModel) (hy : y∈O) : IsUnit (h y).det :=
    actual_native_spin_h_det_unit _ (sy y hy) (hp y hy)
  have iD (i j : Ix3) : DifferentiableAt ℝ (fun y=>((h y)⁻¹) i j) x :=
    reg (actual_native_spin_inverse_h_smooth O h hs sy hp i j)
  have iB (d i j : Ix3) :
      |opticalD d (fun y=>((h y)⁻¹) i j) x|≤B := by
    have F := congrFun (congrFun (norm_original_spatial_inverse_directional h O oo hs unit x (endUnitAxis d) hx) i) j
    unfold opticalD normCutSpatialPartial
    rw [F,Matrix.neg_apply,abs_neg]
    change |∑ k : Ix3,(∑ l : Ix3,((h x)⁻¹) i l*opticalD d (fun y=>h y l k) x)*((h x)⁻¹) k j|≤B
    simp_rw [Finset.sum_mul]
    refine (optical_three_abs_sum _ (3*(K*A*K)) (fun k=>optical_three_abs_sum _ _ (fun l=>?_))).trans_eq ?_
    · rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (inv x hx i l) (step1 l k d) (abs_nonneg _) K0)
        (inv x hx k j) (abs_nonneg _) (mul_nonneg K0 A0)
    · dsimp only [B];ring
  have conn (i k j : Ix3) : |connectionSlots h x i k j|≤L := by
    exact norm_original_true_spatial_Christoffel_price h x K A K0 A0 (inv x hx) step1 k i j
  have num (i j l : Ix3) : |normCutGammaNum h x i j l|≤3*A := by
    let a₁ := opticalD i (fun y=>h y j l) x
    let a₂ := opticalD j (fun y=>h y i l) x
    let a₃ := opticalD l (fun y=>h y i j) x
    change |a₁+a₂-a₃|≤3*A
    have e := (abs_sub (a₁+a₂) a₃).trans (add_le_add (abs_add_le a₁ a₂) (le_refl |a₃|))
    have p₁ : |a₁|≤A := step1 j l i
    have p₂ : |a₂|≤A := step1 i l j
    have p₃ : |a₃|≤A := step1 i j l
    linarith only [e,p₁,p₂,p₃]
  have cd (i j k l : Ix3) :
      |opticalD i (fun y=>connectionSlots h y j k l) x-
        opticalD j (fun y=>connectionSlots h y i k l) x|≤(3/2:ℝ)*(6*B*A+4*K*C) := by
    change |fderiv ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis j) (endUnitAxis l) k) x (endUnitAxis i)-
      fderiv ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis l) k) x (endUnitAxis j)|≤_
    have hC : ∀ u v,ContDiffAt ℝ (1+1) (fun y=>h y u v) x :=
      fun u v=>((hs u v).contDiffAt (oo.mem_nhds hx)).of_le (by simp)
    rw [norm_original_intrinsic_gamma_entry_derivative h _ _ _ _ _ hC iD,
      norm_original_intrinsic_gamma_entry_derivative h _ _ _ _ _ hC iD,←Finset.sum_sub_distrib]
    refine (optical_three_abs_sum _ ((6*B*A+4*K*C)/2) (fun t=>?_)).trans_eq ?_
    · let invD := fun d=>opticalD d (fun y=>((h y)⁻¹) k t) x
      let inv₀ : ℝ := ((h x)⁻¹) k t
      let C₁ := normCutGammaNum h x j l t
      let C₂ := normCutGammaNum h x i l t
      let d₁ := normCutGammaNumDiff h x (endUnitAxis i) j l t
      let d₂ := normCutGammaNumDiff h x (endUnitAxis j) i l t
      change |(invD i*C₁+inv₀*d₁)/2-(invD j*C₂+inv₀*d₂)/2|≤_
      have d : (invD i*C₁+inv₀*d₁)/2-(invD j*C₂+inv₀*d₂)/2=
          (invD i*C₁-invD j*C₂+inv₀*(d₁-d₂))/2 := by ring
      rw [d,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply (abs_add_le _ _).trans
      have D1 : |invD i*C₁|≤B*(3*A) := by
        rw [abs_mul]
        exact mul_le_mul (iB i k t) (num j l t) (abs_nonneg _) B0
      have D2 : |invD j*C₂|≤B*(3*A) := by
        rw [abs_mul]
        exact mul_le_mul (iB j k t) (num i l t) (abs_nonneg _) B0
      have D3 : |inv₀*(d₁-d₂)|≤K*(4*C) := by
        rw [abs_mul]
        exact mul_le_mul (inv x hx k t) (altB i j l t) (abs_nonneg _) K0
      exact (add_le_add ((abs_sub _ _).trans (add_le_add D1 D2)) D3).trans_eq (by ring)
    · ring
  have curv (i j k l : Ix3) : |actualCurvatureSlots h x i j k l|≤N := by
    have cb (d e k l : Ix3) : |(connectionSlots h x d*connectionSlots h x e) k l|≤3*(L*L) := by
      rw [Matrix.mul_apply]
      apply optical_three_abs_sum
      intro t
      rw [abs_mul]
      exact mul_le_mul (conn d k t) (conn e t l) (abs_nonneg _) L0
    change |opticalD i (fun y=>connectionSlots h y j k l) x-
      opticalD j (fun y=>connectionSlots h y i k l) x+
      (connectionSlots h x i*connectionSlots h x j) k l-
      (connectionSlots h x j*connectionSlots h x i) k l|≤N
    exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      (cd i j k l) (cb i j k l))) (cb j i k l))).trans_eq (by dsimp only [N];ring)
  unfold actualNativeFullScalarCurvature
  simp only [←actual_spatial_curvature_slots_are_original O oo h x hx hs sy hp]
  refine (optical_three_abs_sum
    (fun i=>∑ j : Ix3,∑ k : Ix3,actualCurvatureSlots h x i j i k*((h x)⁻¹) k j) (3*(3*(N*K)))
    (fun i=>optical_three_abs_sum _ _ (fun j=>optical_three_abs_sum _ _ (fun k=>?_)))).trans_eq ?_
  · rw [abs_mul]
    exact mul_le_mul (curv i j i k) (inv x hx k j) (abs_nonneg _) N0
  · ring

#print axioms the_same_actual_induced_optical_graph_with_its_original_nonconstant_slope_factor_pays_full_scalar_curvature_from_the_two_height_jets
end
end EMClassification.Tod3.C30RSeatFlux
