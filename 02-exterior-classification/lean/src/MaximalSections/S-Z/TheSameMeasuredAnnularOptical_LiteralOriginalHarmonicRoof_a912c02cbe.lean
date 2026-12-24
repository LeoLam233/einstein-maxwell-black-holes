import C30RTod5TheSameAnnulusAmplitudePaysTheActualUniformPressureChamberWithItsOriginalOpticalRadiusR2
import C30RTod5TheTrueAnnularCoefficientSlotsAndAnIndependentTrialSlopeGiveOneLiteralJointPrimitiveJetR3
import C30RTod5TheActualHalfRateHeightPaysItsOwnUniformAmplitudeNormalizedSlopeAndValueOnEveryTrueFarBallR4
import C30RTod5TheSameLiteralStationaryPressureAndItsTrueBufferedHeightHaveEveryFixedCenterDerivativeWithoutNewGraphDataR2
import C30RTod5TheSameOriginalOpticalAnnuliHaveAllFiniteJetsAfterOneFixedTrueTailBeforeChoosingAWord
import C30RTod5TheExactOriginalPhysicalAnnularPressureHasAllFiniteMixedJetsInItsSameMeasuredRoomR4
import C30RTod5TheActualEmptyAtInfinityGraphGetsItsCentralHessianFromTheSamePhysicalPressureOnEveryTrueAnnulusR3
import C30RTod5TheSameUncutZeroGraphHasItsActualDensitizedMaximalEquationInTheOriginalHarmonicCoordinatesR3

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.RestHarmonic Tod3.RestNewton Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5900000

local notation "V" => SpaceModel
local notation "J" => (V×V)

/-- Apply the existing whole fixed-order interior price to the same physical
pressure at the literal annular scale.  The positive room for all
independent slopes is produced before that estimate and is not an
assumption on the constructed graph. The same small ball is fixed before any jet order. -/
theorem c30rTod5_the_same_physical_stationary_density_and_weak_height_pay_every_fixed_annular_jet_on_one_true_common_interior
    (γ:SpatialCov2)(l s v:V→ℝ)(θ:V→Ix3→ℝ)(vInf R κ:ℝ)(R1:1≤R)(kp:0<κ)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun x=>γ x i j) (restActualExteriorOpen R) ∧
      actualOuterAllCartesianWeightedRates (fun x=>γ x i j) 0 actualOuterPureWeight)
    (as:ContDiffOn ℝ ∞ (fun x=>γ x 0 0/(l x)^2) (restActualExteriorOpen R))
    (aw:actualOuterAllCartesianWeightedRates (fun x=>γ x 0 0/(l x)^2) 2 actualOuterPureWeight)
    (ss:ContDiffOn ℝ ∞ s (restActualExteriorOpen R))
    (sw:actualOuterAllCartesianWeightedRates s 0 actualOuterPureWeight)
    (ts:∀i,ContDiffOn ℝ ∞ (fun x=>θ x i) (restActualExteriorOpen R) ∧
      actualOuterAllCartesianWeightedRates (fun x=>θ x i) 2 actualOuterLogWeight)
    (floors:∀x:V,R<‖x‖→(γ x).transpose=γ x ∧ (1/2:ℝ)≤γ x 0 0 ∧
      (1/2:ℝ)≤(γ x).det ∧ (∀i j,|((γ x)⁻¹) i j|≤2) ∧
      (∀p:V,(1/2:ℝ)*‖p‖^2≤(fun j=>p j) ⬝ᵥ ((γ x)⁻¹ *ᵥ (fun j=>p j))) ∧
      (1/8:ℝ)≤s x ∧ 0<l x ∧ l x≤κ*‖x‖)
    (vs:∀x:V,R<‖x‖→ContDiffAt ℝ ∞ v x)
    (first:RestActualExteriorFirstJetRate (fun x=>v x-vInf) (1/2:ℝ))
    (law:∀x:V,R<‖x‖→0<1-actualOuterNativePressureNormSquare (γ x) (l x) (s x) (θ x)
      (fun j=>normCutSpatialPartial v x j) ∧
      actualSpatialCoordinateDivergence (fun y i=>actualOuterNativePressureRow
        (γ y) (l y) (s y) (θ y) (fun j=>normCutSpatialPartial v y j) i) x=0):
    ∃ T≥1,∃ A≥1,∃ r>0,r≤1/8 ∧
      ∀K:Set V,IsCompact K→K⊆ball 0 r→
        ∀n:ℕ,∃C≥0,∀x:V,T<‖x‖→∀y∈K,
          ‖iteratedFDeriv ℝ n (fun z=>(A*‖x‖^(-(1/2):ℝ))⁻¹*
            restScaledAnnularCentered v x (‖x‖/4) z) y‖≤C:=by
  let a:=fun x=>γ x 0 0/(l x)^2
  obtain ⟨Tp,Tp2,profiles⟩:=
    c30rTod5_the_same_four_original_optical_fields_keep_all_orders_after_one_fixed_annular_tail_start
      γ a s θ R gs as aw ss sw ts
  obtain ⟨C,C0,profile⟩:=profiles 0
  obtain ⟨Tw,Tw2,M,M1,step⟩:=
    c30rTod5_the_same_physical_half_order_height_has_one_amplitude_normalized_value_and_first_jet_on_its_true_annuli
      v vInf R R1 vs first
  let A:=max M C
  have A1:1≤A:=M1.trans (le_max_left _ _)
  have Ap:0<A:=zero_lt_one.trans_le A1
  have CM:C≤A:=le_max_right _ _
  let D:=16*A*(8*κ*(1+C))
  have D0:0≤D:=by dsimp only [D];positivity
  let T:=max (max Tp Tw) (max (2*R) (D^2+1))
  have T1:1≤T:=(by norm_num:(1:ℝ)≤2).trans (Tp2.trans ((le_max_left _ _).trans (le_max_left _ _)))
  let I:={x:V // T<‖x‖}
  let r:I→ℝ:=fun x=>‖x.val‖
  let ρ:I→ℝ:=fun x=>r x/4
  let ε:I→ℝ:=fun x=>A*(r x)^(-(1/2):ℝ)
  let c:I→ℝ:=fun x=>ρ x/ε x
  let k:ℝ:=1/(4*A)
  have rp(x:I):0<r x:=zero_lt_one.trans (T1.trans_lt x.property)
  have r1(x:I):1≤r x:=T1.trans x.property.le
  have rP(x:I):0<ρ x:=div_pos (rp x) (by norm_num)
  have eP(x:I):0<ε x:=mul_pos Ap (Real.rpow_pos_of_pos (rp x) _)
  have cP(x:I):0<c x:=div_pos (rP x) (eP x)
  have kP:0<k:=div_pos zero_lt_one (by positivity)
  have eSmall(x:I):ε x*(8*κ*(1+C))≤1/16:=by
    have zz:D^2≤r x:=by
      have t: D^2+1≤T:=(le_max_right _ _).trans (le_max_right _ _)
      have q:T<r x:=x.property
      linarith only [t,q]
    have sqrtD:D≤(r x)^(1/2:ℝ):=by
      rw [←Real.sqrt_eq_rpow,←Real.sqrt_sq D0]
      exact Real.sqrt_le_sqrt zz
    change A*(r x)^(-(1/2):ℝ)*(8*κ*(1+C))≤1/16
    rw [Real.rpow_neg (rp x).le]
    have aE:A*((r x)^(1/2:ℝ))⁻¹*(8*κ*(1+C))=(D/16)/((r x)^(1/2:ℝ)):=by
      dsimp only [D]
      ring
    rw [aE,div_le_iff₀ (Real.rpow_pos_of_pos (rp x) _)]
    linarith only [sqrtD]
  have eMax(x:I):ε x≤A:=
    (mul_le_mul_of_nonneg_left (by
      rw [Real.rpow_neg (rp x).le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (r1 x) (by norm_num))) Ap.le).trans_eq (mul_one A)
  have timesC(x:I):k*(r x)^(3/2:ℝ)=c x:=by
    apply (eq_div_iff (eP x).ne').2
    change (1/(4*A))*(r x)^(3/2:ℝ)*(A*(r x)^(-(1/2):ℝ))=r x/4
    rw [show (1/(4*A))*(r x)^(3/2:ℝ)*(A*(r x)^(-(1/2):ℝ))=
      (1/(4*A))*A*((r x)^(3/2:ℝ)*(r x)^(-(1/2):ℝ)) by ring,
      ←Real.rpow_add (rp x),show (3/2:ℝ)+ -(1/2)=1 by ring,Real.rpow_one]
    field_simp [Ap.ne']
  let p:I→V→V:=fun x=>restScaledAnnularMap x.val (ρ x)
  let w:I→V→ℝ:=fun x y=>(ε x)⁻¹*restScaledAnnularCentered v x.val (ρ x) y
  let f:=fun x:I=>c30rTod5ReadScaledAnnularOpticalField γ a s θ x.val
  let B₂:=ball (0:V) 2
  let B₁:=ball (0:V) 1
  let O:Set J:=B₂×ˢB₁
  have Oo:IsOpen O:=isOpen_ball.prod isOpen_ball
  have Ov:Convex ℝ O:=(convex_ball _ _).prod (convex_ball _ _)
  have pf(x:I)(y:V)(hy:y∈B₂):R<‖p x y‖:=by
    have t:2*R≤T:=(le_max_left _ _).trans (le_max_right _ _)
    have q:2*R<r x:=t.trans_lt x.property
    have H:r x/2≤‖p x y‖:=(rest_actual_outer_affine_annulus_comparability x.val y (rp x) hy).1
    linarith only [H,q]
  have fS(x:I):ContDiffOn ℝ ∞ (f x) B₂:=(profile x.val ((le_max_left _ _).trans_lt
    ((le_max_left _ _).trans_lt x.property))).1
  have firstP(x:I)(y:V)(hy:y∈B₂):‖iteratedFDeriv ℝ 0 (f x) y‖≤C:=
    (profile x.val ((le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt x.property))).2 y hy 0 le_rfl
  have wd(x:I):ContDiffOn ℝ ∞ (w x) B₂ ∧ ∀y∈B₂,|w x y|≤1 ∧
      ‖fderiv ℝ (w x) y‖≤(1/2:ℝ) ∧ ‖actualGraphSpatialLiftSlope (w x) y‖≤(1/2:ℝ):=
    step x.val ((le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt x.property)) A (le_max_left _ _)
  let P:I→J→C30RTod5ActualAnnularPrimitive:=fun x z=>c30rTod5WireJointPrimitive k (f x z.1,ε x,z.2)
  let Sc:=fun x y=>c x • θ (p x y)
  let g:=fun x y=>γ (p x y)
  let a₀:=fun x y=>(ρ x)^2*a (p x y)
  let s₀:=fun x y=>s (p x y)
  let l₀:=fun x y=>l (p x y)/c x
  have packet(x:I)(y q:V):P x (y,q)=
      (((fun i j=>g x y i j),((a₀ x y,s₀ x y),ε x)),(Sc x y,fun j=>q j)):=by
    change c30rTod5WireJointPrimitive k (f x y,ε x,q)=_
    rw [c30rTod5_literal_joint_primitive_reads_only_the_same_actual_annular_fields_and_the_independent_slope]
    have shift:(fun i=>k*f x y (.inr (.inr i)))=Sc x y:=by
      funext i
      change k*((r x)^(3/2:ℝ)*θ (p x y) i)=c x*θ (p x y) i
      rw [←mul_assoc,timesC]
    rw [shift]
    rfl
  have values(x:I)(y:V)(hy:y∈B₂)(i:C30RTod5OpticalAnnularSlots):|f x y i|≤C:=by
    have h:‖f x y‖≤C:=by simpa only [norm_iteratedFDeriv_zero] using firstP x y hy
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg C0).1 h i
  have sb(x:I)(y:V)(hy:y∈B₂):s₀ x y≤C:= (le_abs_self (s₀ x y)).trans
    (show |s₀ x y|≤C from values x y hy (.inr (.inl 1)))
  have tb(x:I)(y:V)(hy:y∈B₂)(i:Ix3):|Sc x y i|≤1:=by
    have same:Sc x y i=k*f x y (.inr (.inr i)):=by
      change c x*θ (p x y) i=k*((r x)^(3/2:ℝ)*θ (p x y) i)
      rw [←mul_assoc,timesC]
    rw [same,abs_mul,abs_of_pos kP]
    apply (mul_le_mul_of_nonneg_left (values x y hy _) kP.le).trans
    have b:C≤4*A:=by linarith only [CM,A1]
    change 1/(4*A)*C≤1
    rw [one_div,mul_comm,←div_eq_mul_inv]
    exact (div_le_one (by positivity)).2 b
  have rad(x:I)(y:V)(hy:y∈B₂):l (p x y)≤8*κ*ρ x:=by
    have h:‖p x y‖≤2*r x:=(rest_actual_outer_affine_annulus_comparability x.val y (rp x) hy).2
    exact ((floors _ (pf x y hy)).2.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left h kp.le)).trans_eq (by
      dsimp only [ρ];ring)
  have chamber(x:I)(z:J)(hz:z∈O):=
    let H:=floors _ (pf x z.1 hz.1)
    c30rTod5_the_literal_optical_pressure_of_each_independent_trial_slope_has_one_actual_positive_room
      (g x z.1) (l (p x z.1)) (s₀ x z.1) (ρ x) (ε x) κ C (Sc x z.1) z.2
      H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.2.1 (rad x z.1 hz.1)
      (rP x) (eP x) kp H.2.2.2.2.2.1 (sb x z.1 hz.1) (eSmall x) (tb x z.1 hz.1)
      ((by simpa only [mem_ball,dist_zero_right,B₁] using hz.2 : ‖z.2‖<1).le)
  have read(x:I)(y:V)(hy:y∈B₂)(q:V):c30rTod5ActualAnnularPrimitiveRead (P x (y,q))=
      actualOuterSameNativePressureData (g x y) (l₀ x y) (s₀ x y) (Sc x y) (fun j=>q j):=by
    have H:=floors _ (pf x y hy)
    rw [packet]
    have leq:c30rTod5AnnularPrimitiveLambda
        (((fun i j=>g x y i j),((a₀ x y,s₀ x y),ε x)),(Sc x y,fun j=>q j))=l₀ x y:=
      c30rTod5_the_actual_scaled_optical_radius_is_reconstructed_from_its_exact_positive_orbit_slot
        _ _ _ _ ((by norm_num:(0:ℝ)<1/2).trans_le H.2.1)
        H.2.2.2.2.2.2.1 (rP x) (eP x)
    unfold c30rTod5ActualAnnularPrimitiveRead
    rw [leq]
    rfl
  let b:=min (1/2:ℝ) (1/(128*κ^2))
  have bp:0<b:=lt_min (by norm_num) (by positivity)
  let Rb:=max 1 (max C A)
  have Vb(x:I)(z:J)(hz:z∈O):
      ‖P x z‖≤Rb ∧ b≤(c30rTod5AnnularPrimitiveGamma (P x z)).det ∧
      b≤(P x z).1.1 0 0 ∧ b≤(P x z).1.2.1.1 ∧
      b≤1-actualOuterPressureDataNormSquare (c30rTod5ActualAnnularPrimitiveRead (P x z)):=by
    have U:=floors _ (pf x z.1 hz.1)
    have H:=chamber x z hz
    have jR:‖z.2‖<1:=by simpa only [mem_ball,dist_zero_right,B₁] using hz.2
    have hγ:‖(fun i j=>g x z.1 i j : Ix3→Ix3→ℝ)‖≤C:=by
      apply (pi_norm_le_iff_of_nonneg C0).2
      intro i
      apply (pi_norm_le_iff_of_nonneg C0).2
      intro j
      rw [Real.norm_eq_abs]
      exact (show |g x z.1 i j|≤C from values x z.1 hz.1 (.inl (i,j)))
    have hA:‖a₀ x z.1‖≤C:=by
      rw [Real.norm_eq_abs]
      exact (show |a₀ x z.1|≤C from values x z.1 hz.1 (.inr (.inl 0)))
    have hs:‖s₀ x z.1‖≤C:=by
      rw [Real.norm_eq_abs]
      exact (show |s₀ x z.1|≤C from values x z.1 hz.1 (.inr (.inl 1)))
    have ht:‖Sc x z.1‖≤1:=(pi_norm_le_iff_of_nonneg zero_le_one).2 (fun j=>by simpa only [Real.norm_eq_abs] using tb x z.1 hz.1 j)
    have hp:‖fun i=>z.2 i‖≤1:=(pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i=>
      (show ‖z.2 i‖≤‖z.2‖ from PiLp.norm_apply_le z.2 i).trans jR.le)
    have nP:‖P x z‖≤Rb:=by
      have H₀:P x z=P x (z.1,z.2):=by cases z;rfl
      rw [H₀,packet]
      simp only [Prod.norm_def,max_le_iff]
      exact ⟨⟨hγ.trans ((le_max_left C A).trans (le_max_right 1 _)),
        ⟨⟨hA.trans ((le_max_left C A).trans (le_max_right 1 _)),
        hs.trans ((le_max_left C A).trans (le_max_right 1 _))⟩,
        (show ‖ε x‖≤A by rw [Real.norm_eq_abs,abs_of_pos (eP x)]; exact eMax x).trans
          ((le_max_right C A).trans (le_max_right 1 _))⟩⟩,
        ht.trans (le_max_left _ _),hp.trans (le_max_left _ _)⟩
    have pc:P x z=P x (z.1,z.2):=by cases z;rfl
    have pg:c30rTod5AnnularPrimitiveGamma (P x z)=g x z.1:=by
      rw [pc,packet];rfl
    have p₀:(P x z).1.1 0 0=g x z.1 0 0:=by rw [pc,packet]
    have pa:(P x z).1.2.1.1=a₀ x z.1:=by rw [pc,packet]
    refine ⟨nP,(min_le_left _ _).trans (pg.symm ▸ U.2.2.1),
      (min_le_left _ _).trans (p₀.symm ▸ U.2.1),
      (min_le_right _ _).trans (pa.symm ▸ H.2.1),?_⟩
    rw [pc,read x z.1 hz.1]
    rw [(actualOuter_parameter_data_reads_exactly_same_native_pressure (g x z.1) (l₀ x z.1)
      (s₀ x z.1) (Sc x z.1) (fun j=>z.2 j) 0).1]
    exact (min_le_left _ _).trans H.2.2.2.1
  let F:=fun x i=>actualOuterPressureDataRow i∘c30rTod5ActualAnnularPrimitiveRead∘P x
  have allF(N:ℕ):∃ B≥0,(∀x i,ContDiffOn ℝ ∞ (F x i) O) ∧
    ∀x i z,z∈O→∀n≤N,‖iteratedFDeriv ℝ n (F x i) z‖≤B:=by
    obtain ⟨C',C'0,now⟩:=profiles N
    have jet(x:I)(y:V)(hy:y∈B₂)(n:ℕ)(hn:n≤N):‖iteratedFDeriv ℝ n (f x) y‖≤C':=
      (now x.val ((le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt x.property))).2 y hy n hn
    obtain ⟨E,E1,PS,PJ⟩:=
      c30rTod5_the_same_literal_joint_primitive_keeps_every_fixed_finite_order_of_the_original_profile_before_inserting_the_true_slope
        f ε k C' C'0 N fS jet
    exact c30rTod5_the_same_actual_finite_optical_family_has_every_fixed_joint_jet_order_in_its_true_pressure_room
      P O Oo Rb b E bp E1 N PS Vb PJ
  obtain ⟨_,_,FS,_⟩:=allF 0
  have jetF(n:ℕ):∃C≥0,∀x i z,z∈O→‖iteratedFDeriv ℝ n (F x i) z‖≤C:=by
    obtain ⟨D',D'0,_,h⟩:=allF n
    exact ⟨D',D'0,fun x i z hz=>h x i z hz n le_rfl⟩
  have row(x:I)(y:V)(hy:y∈B₂)(q:V)(i:Ix3):
      F x i (y,q)=actualOuterNativePressureRow (g x y) (l₀ x y) (s₀ x y) (Sc x y) (fun j=>q j) i:=by
    change actualOuterPressureDataRow i (c30rTod5ActualAnnularPrimitiveRead (P x (y,q)))=_
    rw [read x y hy]
    exact (actualOuter_parameter_data_reads_exactly_same_native_pressure (g x y) (l₀ x y)
      (s₀ x y) (Sc x y) (fun j=>q j) i).2
  have symbol(x:I)(z:J)(hz:z∈O):=
    let H:=chamber x z hz
    let U:=floors _ (pf x z.1 hz.1)
    c30rTod5_the_exact_outer_pressure_rows_have_their_true_symmetric_uniformly_elliptic_slope_matrix
      (F x) z (g x z.1) (l₀ x z.1) (s₀ x z.1) (1/16) (1/2) (Sc x z.1)
      (fun i=>((FS x i).contDiffAt (Oo.mem_nhds hz)).differentiableAt (by simp))
      (fun i q=>row x z.1 hz.1 q i)
      (div_pos U.2.2.2.2.2.2.1 (cP x)) ((by norm_num:(0:ℝ)<1/8).trans_le U.2.2.2.2.2.1)
      (by norm_num) (by norm_num) H.2.2.1
      (fun i j=>by
        have gt:(g x z.1).transpose=g x z.1:=U.1
        have it:((g x z.1)⁻¹).transpose=(g x z.1)⁻¹:=by rw [Matrix.transpose_nonsing_inv,gt]
        exact (congrArg (fun W:Matrix Ix3 Ix3 ℝ=>W i j) it).symm)
      ⟨(by norm_num:(0:ℝ)<1/2).trans_le H.2.2.2.1,H.2.2.2.2⟩ U.2.2.2.2.1
  let U:=restActualExteriorOpen R
  have Uo:IsOpen U:=isOpen_lt continuous_const continuous_norm
  have rawS:∀x∈U,∀i,DifferentiableAt ℝ (fun y=>actualOuterNativePressureRow (γ y) (l y) (s y) (θ y)
        (fun j=>normCutSpatialPartial v y j) i) x:=
    c30rTod5_the_true_raw_stationary_current_is_differentiable_on_the_same_positive_height_graph
      γ l a s v θ U Uo (fun i j=>(gs i j).1) as ss (fun i=>(ts i).1)
      (fun x hx=>((vs x hx).of_le (by simp)).contDiffWithinAt)
      (fun x hx=>let h:=floors x hx;⟨(by norm_num:(0:ℝ)<1/2).trans_le h.2.2.1,
        (by norm_num:(0:ℝ)<1/2).trans_le h.2.1,h.2.2.2.2.2.2.1,rfl⟩)
      (fun x hx=>(law x hx).1)
  have near(x:I)(y:V)(hy:y∈B₂):∀ᶠz in 𝓝 (p x y),z∈U:=Uo.mem_nhds (pf x y hy)
  have scaled(x:I)(y:V)(hy:y∈B₂):=
    c30rTod5_the_true_cartesian_annulus_and_the_actual_height_amplitude_read_the_same_pressure_equation_with_both_jet_scales
      γ l s v θ x.val y (ρ x) (ε x) (rP x) (eP x)
      ((vs _ (pf x y hy)).of_le (by simp))
      ((near x y hy).mono (fun z hz=>(vs z hz).differentiableAt (by simp)))
      (rawS _ (pf x y hy))
  have classicalLaw(x:I)(y:V)(hy:y∈B₂):
      ∑i:Ix3,graphDir (endUnitAxis i) (fun z=>F x i (z,actualGraphSpatialLiftSlope (w x) z)) y=0:=by
    let Fc:=fun z i=>actualOuterNativePressureRow (g x z) (l₀ x z) (s₀ x z) (Sc x z)
      (fun j=>normCutSpatialPartial (w x) z j) i
    have E(i:Ix3):(fun z=>F x i (z,actualGraphSpatialLiftSlope (w x) z))=ᶠ[𝓝 y](fun z=>Fc z i):=by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      rw [row x z hz]
      simp only [Fc,c30rTod5_the_genuine_height_slope_in_the_stationary_jet_equals_its_written_spatial_partial]
    calc
      _ = ∑i:Ix3,normCutSpatialPartial (fun z=>Fc z i) y i:=by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun L:V→L[ℝ]ℝ=>L (endUnitAxis i)) (E i).fderiv_eq
      _ = _ := (scaled x y hy).2.2.trans (by
        rw [show (∑i:Ix3,normCutSpatialPartial (fun z=>actualOuterNativePressureRow (γ z) (l z)
          (s z) (θ z) (fun j=>normCutSpatialPartial v z j) i) (p x y) i)=0 from (law _ (pf x y hy)).2]
        ring)
  have axis0:‖endUnitAxis (0:Ix3)‖=1:=by
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one 0
  have xI:T<‖(T+1) • endUnitAxis (0:Ix3)‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith only [T1]),axis0,mul_one]
    linarith
  letI:Nonempty I:=⟨⟨(T+1) • endUnitAxis (0:Ix3),xI⟩⟩
  obtain ⟨r',rp',rR,inside⟩:=
    c30rTod5_the_same_stationary_physical_graph_family_has_every_interior_derivative_from_its_actual_pressure_and_all_independent_slope_jets
      F w O Oo Ov (1/2) (1/32) 1 (by norm_num) zero_le_one
      (fun x=>(wd x).1)
      (fun x y hy=>by simpa using (wd x).2 y hy |>.2.1)
      (fun x y hy=>(wd x).2 y hy |>.1)
      (fun x y hy=>⟨hy,by rw [mem_ball,dist_zero_right];exact
        ((wd x).2 y hy |>.2.2).trans_lt (by norm_num)⟩)
      FS jetF
      (fun x z hz u=>by simpa only [show (1/16:ℝ)*(1/2)=1/32 by ring] using (symbol x z hz).2 u)
      (fun x z hz=>(symbol x z hz).1) classicalLaw
  refine ⟨T,T1,A,A1,r',rp',rR,fun K Kc Ks n=>?_⟩
  obtain ⟨C',C'0,paid⟩:=inside K Kc Ks n
  exact ⟨C',C'0,fun x hx y hy=>paid ⟨x,hx⟩ y hy⟩

#print axioms c30rTod5_the_same_physical_stationary_density_and_weak_height_pay_every_fixed_annular_jet_on_one_true_common_interior
end
end EMClassification.Tod4
