import C30RTod5TheSameFinitePhysicalOpticalAnnularSlotsPayAllJointPressureJetsBeforeTheGraphSlopeIsInsertedR2
import C30RTod5TheNativeOuterPressureCarriesItsSymmetricEllipticPrincipalMatrixInItsOwnIndependentPhysicalSlopeR3
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PRESSURE_TRUE_CINFTY_SLOPE_ROOM
import TOD4_GRAPH_APPENDIX_ACTUAL_LINEARIZED_LOCAL_REGULAR
import C30RTod5TheTrueHarmonicAnnulusAndHeightAmplitudePreserveItsOwnExactStationaryPressureAndBothWrittenJets

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

theorem c30rTod5_the_actual_scaled_optical_radius_is_reconstructed_from_its_exact_positive_orbit_slot
    (g l ρ ε:ℝ)(g0:0<g)(l0:0<l)(r0:0<ρ)(e0:0<ε):
    ε * Real.sqrt (g / (ρ^2*(g/l^2)))=l/(ρ/ε):=by
  have Q:g / (ρ^2*(g/l^2))=(l/ρ)^2:=by
    field_simp [g0.ne',l0.ne',r0.ne']
  rw [Q,Real.sqrt_sq (div_nonneg l0.le r0.le)]
  field_simp [r0.ne',e0.ne']

theorem c30rTod5_the_literal_optical_pressure_of_each_independent_trial_slope_has_one_actual_positive_room
    (γ:Matrix Ix3 Ix3 ℝ)(l s ρ ε κ K:ℝ)(θ:Ix3→ℝ)(p:SpaceModel)
    (G:(1/2:ℝ)≤γ 0 0)(D:(1/2:ℝ)≤γ.det)
    (inv:∀i j,|γ⁻¹ i j|≤2)
    (E:∀v:SpaceModel,(1/2:ℝ)*‖v‖^2≤(fun i=>v i) ⬝ᵥ
      (γ⁻¹ *ᵥ (fun i=>v i)))
    (lp:0<l)(lb:l≤8*κ*ρ)(rp:0<ρ)(ep:0<ε)(kp:0<κ)
    (sl:(1/8:ℝ)≤s)(sh:s≤K)
    (small:ε*(8*κ*(1+K))≤1/16)
    (tt:∀i,|θ i|≤1)(pp:‖p‖≤1):
    let z:C30RTod5ActualAnnularPrimitive :=
      (((fun i j=>γ i j),((ρ^2*(γ 0 0/l^2),s),ε)),(θ,fun i=>p i))
    let b:=l/(ρ/ε)
    c30rTod5AnnularPrimitiveLambda z=b ∧
    (1/(128*κ^2))≤z.1.2.1.1 ∧
    (1/16:ℝ)≤Real.sqrt γ.det*s ∧
    (1/2:ℝ)≤1-actualOuterNativePressureNormSquare γ b s θ (fun i=>p i) ∧
    1-actualOuterNativePressureNormSquare γ b s θ (fun i=>p i)≤1:=by
  intro z b
  have gp:0<γ 0 0:=(by norm_num:(0:ℝ)<1/2).trans_le G
  have sp:0<s:=(by norm_num:(0:ℝ)<1/8).trans_le sl
  have bp:0<b:=div_pos lp (div_pos rp ep)
  have W:c30rTod5AnnularPrimitiveLambda z=b:=
    c30rTod5_the_actual_scaled_optical_radius_is_reconstructed_from_its_exact_positive_orbit_slot
      _ _ _ _ gp lp rp ep
  have ak:1/(128*κ^2)≤z.1.2.1.1:=by
    change 1/(128*κ^2)≤ρ^2*(γ 0 0/l^2)
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (pow_pos lp 2)).2
    have lim:=pow_le_pow_left₀ lp.le lb 2
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left lim (by positivity)
      _ = ρ^2*(1/2:ℝ):=by field_simp [kp.ne'];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left G (sq_nonneg _)
  have fd:(1/16:ℝ)≤Real.sqrt γ.det*s:=by
    have root:(1/2:ℝ)≤Real.sqrt γ.det:=by
      rw [←Real.sqrt_sq (by norm_num : (0:ℝ)≤1/2)]
      exact Real.sqrt_le_sqrt ((by norm_num : (1/2:ℝ)^2≤1/2).trans D)
    calc
      _ = (1/2:ℝ)*(1/8):=by ring
      _ ≤ _ := mul_le_mul root sl (by norm_num) (Real.sqrt_nonneg _)
  let v:SpaceModel:=WithLp.toLp 2 ((fun i=>p i)+θ)
  let Wq:ℝ:=(fun i=>v i) ⬝ᵥ (γ⁻¹ *ᵥ (fun i=>v i))
  have w0:0≤Wq:=(mul_nonneg (by norm_num) (sq_nonneg _)).trans (E v)
  have v2(i:Ix3):|v i|≤2:=by
    have pi:|p i|≤1:= (show ‖p i‖≤‖p‖ from PiLp.norm_apply_le p i).trans pp
    change |p i+θ i|≤2
    exact (abs_add_le _ _).trans (by linarith only [pi,tt i])
  have wx(i j:Ix3):v i*(γ⁻¹ i j*v j)≤8:=by
    calc
      _ ≤ |v i*(γ⁻¹ i j*v j)|:=le_abs_self _
      _ ≤ 8:=by
        simp only [abs_mul]
        have L:|(γ⁻¹) i j| * |v j|≤2*2:=mul_le_mul (inv i j) (v2 j) (abs_nonneg _) (by norm_num)
        exact (mul_le_mul (v2 i) L (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)).trans_eq (by norm_num)
  have w72:Wq≤72:=by
    change (∑ i:Ix3,v i*(∑ j:Ix3,γ⁻¹ i j*v j))≤72
    simp only [Finset.mul_sum]
    calc
      _ ≤ ∑ _i:Ix3,∑ _j:Ix3,(8:ℝ) :=Finset.sum_le_sum
        (fun i _=>Finset.sum_le_sum (fun j _=>wx i j))
      _ = _:=by norm_num
  have bL:b≤ε*(8*κ):=by
    have q:l/ρ≤8*κ:=(div_le_iff₀ rp).2 (lb.trans_eq (by ring))
    have he:b=ε*(l/ρ):=by dsimp only [b];field_simp [rp.ne',ep.ne']
    rw [he]
    exact mul_le_mul_of_nonneg_left q ep.le
  have bk:b*s≤1/16:=by
    calc
      _ ≤ (ε*(8*κ))*(1+K):=mul_le_mul bL (sh.trans (le_add_of_nonneg_left zero_le_one))
        sp.le (by positivity)
      _ = ε*(8*κ*(1+K)):=by ring
      _ ≤ _:=small
  have qe:actualOuterNativePressureNormSquare γ b s θ (fun i=>p i)=(b*s)^2*Wq:=by
    unfold actualOuterNativePressureNormSquare Wq v
    ring
  have Bk:(b*s)^2≤(1/16:ℝ)^2:=pow_le_pow_left₀ (mul_nonneg bp.le sp.le) bk 2
  refine ⟨W,ak,fd,?_,?_⟩
  · rw [qe]
    have h:=mul_le_mul Bk w72 w0 (sq_nonneg (1/16:ℝ))
    norm_num at h
    linarith only [h]
  · rw [qe]
    exact sub_le_self _ (mul_nonneg (sq_nonneg _) w0)

theorem c30rTod5_the_true_raw_stationary_current_is_differentiable_on_the_same_positive_height_graph
    (γ:SpatialCov2)(l a s v:SpaceModel→ℝ)(θ:SpaceModel→Ix3→ℝ)
    (U:Set SpaceModel)(Uo:IsOpen U)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun x=>γ x i j) U)
    (ac:ContDiffOn ℝ ∞ a U)(sc:ContDiffOn ℝ ∞ s U)
    (ts:∀i,ContDiffOn ℝ ∞ (fun x=>θ x i) U)
    (vs:ContDiffOn ℝ 2 v U)
    (pos:∀x∈U,0<(γ x).det ∧ 0<γ x 0 0 ∧ 0<l x ∧ a x=γ x 0 0/(l x)^2)
    (pres:∀x∈U,0<1-actualOuterNativePressureNormSquare (γ x) (l x) (s x) (θ x)
      (fun j=>normCutSpatialPartial v x j)):
    ∀x∈U,∀i,DifferentiableAt ℝ (fun y=>actualOuterNativePressureRow (γ y) (l y) (s y) (θ y)
      (fun j=>normCutSpatialPartial v y j) i) x:=by
  have lC:ContDiffOn ℝ ∞ l U:=by
    have ap(x:SpaceModel)(hx:x∈U):0<a x:=by
      rw [(pos x hx).2.2.2]
      exact div_pos (pos x hx).2.1 (pow_pos (pos x hx).2.2.1 _)
    have hd:ContDiffOn ℝ ∞ (fun x=>γ x 0 0/a x) U:=(gs 0 0).div ac (fun x hx=>(ap x hx).ne')
    have h:ContDiffOn ℝ ∞ (fun x=>Real.sqrt (γ x 0 0/a x)) U:=
      hd.sqrt (fun x hx=>(div_pos (pos x hx).2.1 (ap x hx)).ne')
    refine h.congr (fun x hx=>?_)
    have P:=pos x hx
    rw [P.2.2.2]
    simpa only [one_pow,one_mul,div_one,one_div] using
      (c30rTod5_the_actual_scaled_optical_radius_is_reconstructed_from_its_exact_positive_orbit_slot
        (γ x 0 0) (l x) 1 1 P.2.1 P.2.2.1 zero_lt_one zero_lt_one).symm
  let A:=U×ˢ (univ:Set SpaceModel)
  let R:=fun z:SpaceModel×SpaceModel=>actualOuterNativePressureNormSquare (γ z.1) (l z.1) (s z.1) (θ z.1) (fun i=>z.2 i)
  let F:=fun (i:Ix3)(z:SpaceModel×SpaceModel)=>actualOuterNativePressureRow
    (γ z.1) (l z.1) (s z.1) (θ z.1) (fun j=>z.2 j) i
  have Ao:IsOpen A:=Uo.prod isOpen_univ
  have rs:ContDiffOn ℝ ∞ R A:=(actualOuter_native_pressure_coefficients_are_smooth_in_same_annular_room
    γ l s θ A U (fun _ h=>h.1) gs (fun x hx=>(pos x hx).1) lC sc ts).1
  let O:=A∩R ⁻¹' Set.Iio 1
  have Oo:IsOpen O:=rs.continuousOn.isOpen_inter_preimage Ao isOpen_Iio
  have Fd(i:Ix3):ContDiffOn ℝ ∞ (F i) O:=
    (actualOuter_native_pressure_coefficients_are_smooth_in_same_annular_room
      γ l s θ O U (fun _ h=>h.1.1) gs (fun x hx=>(pos x hx).1) lC sc ts).2
      (fun _ h=>sub_pos.mpr h.2) i
  let P:=fun y=>(y,actualGraphSpatialLiftSlope v y)
  have pc:ContDiffOn ℝ 1 P U:=
    actualGraphStationaryJetProject.contDiff.comp_contDiffOn
      (actualGraph_full_jet_local_regular U Uo v 1 (vs.of_le (by norm_num)))
  have sl(y:SpaceModel)(i:Ix3):actualGraphSpatialLiftSlope v y i=normCutSpatialPartial v y i:=by
    unfold actualGraphSpatialLiftSlope normCutSpatialPartial
    rw [endUnitAxis_basis]
    rfl
  have hP:MapsTo P U O:=by
    intro y hy
    refine ⟨⟨hy,mem_univ _⟩,?_⟩
    change R (P y)<1
    have e:(fun i=>(P y).2 i)=(fun i=>normCutSpatialPartial v y i):=funext (sl y)
    dsimp only [R]
    rw [e]
    exact sub_pos.mp (pres y hy)
  intro x hx i
  have h:(fun y=>actualOuterNativePressureRow (γ y) (l y) (s y) (θ y)
      (fun j=>normCutSpatialPartial v y j) i)=F i∘P:=by
    funext y
    simp only [Function.comp_apply,F,P,sl]
  rw [h]
  exact ((((Fd i).of_le (by simp : (1:WithTop ENat)≤∞)).comp pc hP).contDiffAt
    (Uo.mem_nhds hx)).differentiableAt one_ne_zero

#print axioms c30rTod5_the_actual_scaled_optical_radius_is_reconstructed_from_its_exact_positive_orbit_slot
#print axioms c30rTod5_the_literal_optical_pressure_of_each_independent_trial_slope_has_one_actual_positive_room
#print axioms c30rTod5_the_true_raw_stationary_current_is_differentiable_on_the_same_positive_height_graph
end
end EMClassification.Tod4

