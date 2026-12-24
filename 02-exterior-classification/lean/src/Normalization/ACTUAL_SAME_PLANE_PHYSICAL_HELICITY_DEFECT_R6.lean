import TOD2_NORM_ACTUAL_NORMAL_HELICITY_FIELD_COST_R5
import TOD2_NORM_ACTUAL_PLANE_DPHI_EQUALS_HELICITY_ROW_R4
import TOD2_NORM_SAME_NATIVE_MAXWELL_DEFECT_WEIGHTED_R3

/-! Quantify the actual physical helicity at one point
on the actual plane. The downward slots are F and *F
of that very metric, the φ derivative is the same
physical row, and all sizes are paid in the deterministic
stationary-normal frame. -/
namespace EMClassification
open Matrix Tod4 RadialLiftIVP
open scoped Matrix BigOperators ContDiff ComplexConjugate
noncomputable section
set_option maxRecDepth 4910
set_option maxHeartbeats 4870000
local notation "E" => SpaceModel
local notation "U" => NormTransverseCylinder
local notation "X" => NormPlane
local notation "V4" => SpaceTimeModel

theorem norm_actual_same_planar_helicity_defect_from_physical_rows
    (b:E→Ix3→ℝ) (h:Matrix Ix3 Ix3 ℝ) (F:FourMatrix) (f:ℝ)
    (Z:ℝ) (v:X→ℝ) (x:X) (φ:X→ℂ)
    (dv:DifferentiableAt ℝ v x) (f0:0<f)
    (ε τ R W Jf JM K H:ℝ)
    (e0:0≤ε) (e1:ε≤1) (τ0:0≤τ) (τ1:τ≤1/720) (JM0:0≤JM) (ts:τ≤JM*ε^2)
    (r0:0<R) (w0:0≤W) (Wε:R*W≤ε) (Jf0:0≤Jf) (sf:Real.sqrt f≤Jf*ε)
    (k0:0≤K) (H0:0≤H)
    (sym:hᵀ=h) (bt:1/2≤b (normPhysicalUnscaledTransverseCollar Z v (0,x)) 2)
    (close:∀i j:Ix3,|h i j-(if i=j then 1 else 0)|≤τ)
    (bq:∀i:Fin 2,
      |normActualTransverseShiftRatio b (normPhysicalUnscaledTransverseCollar Z v (0,x)) i|≤τ)
    (alt:∀i j,F i j= -F j i)
    (size:let y := normPhysicalUnscaledTransverseCollar Z v (0,x)
      let G := normOriginalStationaryMetricBlock f (b y) h
      ∀i j:Ix4, |F i j|≤K*W ∧ |physicalPointDual G F 1 i j|≤K*W)
    (Aprice:∀i,|normActualTransverseShiftOffPlane (normActualTransverseShiftRatio b) Z v (0,x) i|≤H)
    (receive:let P := normPhysicalUnscaledTransverseCollar Z v
      let G := normOriginalStationaryMetricBlock f (b (P (0,x))) h
      let d := normActualPhysicalMaxwellComplexCovector F (physicalPointDual G F 1)
      ∀u:X,fderiv ℝ φ x u=d (fderiv ℝ P (0,x) (0,u))) :
    let d₀ := fderiv ℝ φ x (normTruePlanarEndpointAxis 0)
    let d₁ := fderiv ℝ φ x (normTruePlanarEndpointAxis 1)
    let C := 32*(64:ℝ)^2*K
    let M := 180*JM
    ‖d₀+Complex.I*d₁‖≤(4*C*Jf+2*M+(2+4*M)*C)*ε*
        (W*Real.sqrt f+H/R+‖d₀‖+‖d₁‖) := by
  intro d₀ d₁ C M
  let P := normPhysicalUnscaledTransverseCollar Z v
  let y := P (0,x)
  let b₀ := b y
  let G := normOriginalStationaryMetricBlock f b₀ h
  let B := physicalPointDual G F 1
  let β := normActualFixedSpatialShiftLength h b₀
  let N := normActualFixedSpatialLapse f h b₀
  let Y := normActualFixedSpatialUnitShift h b₀
  let V := normGramPositiveInverseRootAt (normActualStationaryGramCoordinates h b₀)
  let e := normTransverseActualOrthoBasis b₀ V
  let J := normOriginalStationaryFrameColumns Y (e 0) (e 1)
  let A := J*normStationaryTimeToUnitNormal N β
  let Bₐ := complexPhysicalPair (Aᵀ*F*A) (Aᵀ*B*A)
  let d := normActualPhysicalMaxwellComplexCovector F B
  let dw := d (fderiv ℝ P (0,x) (1,0))
  let q := fun i=>normActualTransverseShiftOffPlane (normActualTransverseShiftRatio b) Z v (0,x) i
  let u := fun i:Fin 2=> d (fderiv ℝ P (0,x) (0,normTruePlanarEndpointAxis i))-(q i:ℂ)*dw
  let z := fun i:Fin 2=>∑j:Fin 2,(V i j:ℂ)*u j
  have bsmall (i:Fin 2) : |b₀ i.castSucc/b₀ (2:Ix3)|≤τ := bq i
  have ct : τ≤(1:ℝ)/48 := τ1.trans (by norm_num)
  obtain ⟨_,_,_,_,bpos,npos,n2,_,ori,gmet,vm,_,_,nβ,_,_⟩ :=
    norm_actual_fixed_stationary_frame_from_same_phase f τ b₀ h f0 τ0 ct sym bt close bsmall
  have gNeg : G.det<0 := by
    have D := congrArg Matrix.det (show normTwistGram f β=Jᵀ*G*J from gmet)
    rw [norm_twist_actual_frame_determinant,←n2,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at D
    have id : G.det*J.det^2= -(N^2) := calc
      _=J.det*G.det*J.det := by ring
      _=_ := D.symm
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg h (sq_nonneg J.det))) (id.trans_lt (neg_lt_zero.mpr (sq_pos_of_pos npos)))
  have Fb (i j:Ix4) : |F i j|≤K*W := (size i j).1
  have Bb (i j:Ix4) : |B i j|≤K*W := (size i j).2
  have Kslot (i j:Ix4) : |A i j|≤64 :=
    (norm_actual_true_stationary_normal_frame_uniform_values f τ b₀ h f0 τ0 τ1 sym bt close bsmall).2.2 i j
  have Uprice (j:Ix4) : ‖Bₐ 0 j‖≤C*W :=
    (norm_actual_normal_helicity_from_native_slot_cost F B A 64 (K*W)
      (by norm_num) (mul_nonneg k0 w0) Fb Bb Kslot j).trans_eq (by unfold C;ring)
  have wd : ‖dw‖≤C*W := by
    have a := norm_actual_vertical_Maxwell_complex_slot_price F B Z v (0,x) dv
    exact a.trans (by unfold C;nlinarith only [Fb 0 3,Bb 0 3,mul_nonneg k0 w0])
  have hel := norm_actual_same_native_helicity_in_true_tilted_tangent_slots G F b Y V Z v (0,x) dv
    N f β npos bpos n2 gNeg alt ori gmet
  have zn : z 0+Complex.I*z 1=((f/(N+β):ℝ):ℂ)*(Bₐ 0 2+Complex.I*Bₐ 0 3) := hel
  have Uᵢ (i:Fin 2) : u i=fderiv ℝ φ x (normTruePlanarEndpointAxis i)-(q i:ℂ)*dw := by
    unfold u
    rw [receive]
  have Zᵢ (i:Fin 2) : z i=(V i 0:ℂ)*u 0+(V i 1:ℂ)*u 1 := by
    simp [z,Fin.sum_univ_succ]
  have Mc (i j:Fin 2) : |V i j-(1:TransverseMatrix) i j|≤M*ε^2 :=
    (vm i j).trans ((mul_le_mul_of_nonneg_left ts (by norm_num : (0:ℝ)≤180)).trans_eq (by unfold M;ring))
  exact norm_same_native_Maxwell_defect_weighted d₀ d₁ dw (u 0) (u 1) (z 0) (z 1) (Bₐ 0 2) (Bₐ 0 3)
    (q 0) (q 1) (V 0 0) (V 0 1) (V 1 0) (V 1 1) R ε W f N β C Jf M H
    r0 e0 e1 w0 f0.le (by positivity) Jf0 (by positivity) H0 nβ Wε sf
    (by simpa using Mc 0 0) (by simpa using Mc 0 1) (by simpa using Mc 1 0) (by simpa using Mc 1 1)
    (Aprice 0) (Aprice 1) (Uᵢ 0) (Uᵢ 1) (Zᵢ 0) (Zᵢ 1) (Uprice 2) (Uprice 3) wd zn

end
end EMClassification
#print axioms EMClassification.norm_actual_same_planar_helicity_defect_from_physical_rows
