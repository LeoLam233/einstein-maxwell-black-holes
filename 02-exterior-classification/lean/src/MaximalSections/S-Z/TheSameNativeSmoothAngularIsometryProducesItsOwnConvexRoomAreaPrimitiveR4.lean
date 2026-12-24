import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import TOD2_FORWARD_KN_ACTUAL_EACH_CONVEX_HORIZON_ROOM_CONSTRUCTS_ITS_OWN_SMOOTH_AREA_PRIMITIVE_DIRECTLY_FROM_THE_NONROUND_METRIC_AND_ITS_KILLING_SHIFT_M47

namespace EMClassification.Tod4
open Set Function Filter
open Tod3.Recovery
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

section GeneralChart
variable {Ang : Type*} [NormedAddCommGroup Ang] [NormedSpace ℝ Ang]
local notation "TZ" => ℝ × Ang
local notation "Form" => Ang →L[ℝ] Ang →L[ℝ] ℝ

private theorem sameTimePathDerivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (v : ℝ → E) (s : ℝ) (J : E →L[ℝ] F) (u : E)
    (Dg : HasFDerivAt g J (v s)) (Dv : HasDerivAt v u s) :
    HasDerivAt (fun t => g (v t)) (J u) s := by
  have H := (Dg.comp s Dv.hasFDerivAt).hasDerivAt
  change HasDerivAt (fun t : ℝ => g (v t)) (J ((1 : ℝ) • u)) s at H
  simpa only [one_smul] using H

def c30rTod5PhysicalChartAngularVelocity (φ : TZ → Ang) (y : Ang) : Ang :=
  fderiv ℝ φ (0,y) (1,0)

/-- In one actual smooth angular chart, differentiating the time-indexed
pullback of the same positive metric gives its full Killing identity.
This uses the mixed second derivative of the actual action, so no
independent assignment of a velocity derivative is made. Taking
(v,w) to be the two chart basis vectors gives precisely rows 00, 01, 11. -/
theorem c30rTod5_the_actual_angular_chart_action_gives_its_velocity_first_jet_and_the_true_metric_Killing_identity
    (φ : TZ → Ang) (γ : Ang → Form) (z v w : Ang)
    (φC : ContDiffAt ℝ 2 φ (0,z)) (γC : DifferentiableAt ℝ γ z)
    (id₀ : (fun y : Ang => φ (0,y)) =ᶠ[𝓝 z] id)
    (preserved : ∀ᶠ t : ℝ in 𝓝 0,
      γ (φ (t,z)) (fderiv ℝ φ (t,z) (0,v)) (fderiv ℝ φ (t,z) (0,w)) = γ z v w) :
    let V := c30rTod5PhysicalChartAngularVelocity φ
    DifferentiableAt ℝ V z ∧ ((fderiv ℝ γ z (V z)) v w +
      γ z (fderiv ℝ V z v) w + γ z v (fderiv ℝ V z w) = 0) := by
  intro V
  let H := (0 : Ang →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Ang)
  let J := fderiv ℝ φ (0,z)
  let dJ := fderiv ℝ (fderiv ℝ φ) (0,z)
  have φD : HasFDerivAt φ J (0,z) :=
    (φC.differentiableAt (by norm_num)).hasFDerivAt
  have S : ContDiffAt ℝ 1 (fderiv ℝ φ) (0,z) :=
    φC.fderiv_right (by norm_num [minSmoothness])
  have φDD : HasFDerivAt (fderiv ℝ φ) dJ (0,z) :=
    (S.differentiableAt (by norm_num)).hasFDerivAt
  have J₀ (a : Ang) : J (0,a) = a := by
    have read : HasFDerivAt (fun y : Ang => φ (0,y)) (J.comp H) z :=
      φD.comp z H.hasFDerivAt
    have basis : HasFDerivAt (fun y : Ang => φ (0,y)) (ContinuousLinearMap.id ℝ Ang) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq id₀
    exact congrArg (fun W : Ang →L[ℝ] Ang => W a) (read.unique basis)
  have p₀ : φ (0,z) = z := id₀.self_of_nhds
  have time : HasDerivAt (fun t : ℝ => (t,z)) (1,0) 0 := by
    have eq : (fun t : ℝ => (t,z)) = (fun t : ℝ => ((0 : ℝ),z) + t • ((1 : ℝ),(0 : Ang))) := by
      funext t
      apply Prod.ext <;> simp [Prod.smul_mk]
    rw [eq]
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const ((1 : ℝ),(0 : Ang))).const_add ((0 : ℝ),z))
  have dF : HasDerivAt (fun t : ℝ => φ (t,z)) (V z) 0 :=
    φD.comp_hasDerivAt_of_eq 0 time rfl
  have dtJ : HasDerivAt (fun t : ℝ => fderiv ℝ φ (t,z)) (dJ (1,0)) 0 :=
    φDD.comp_hasDerivAt_of_eq 0 time rfl
  let ev : (TZ →L[ℝ] Ang) →L[ℝ] Ang := ContinuousLinearMap.apply ℝ Ang ((1 : ℝ), (0 : Ang))
  have dV : HasFDerivAt V (ev.comp (dJ.comp H)) z :=
    ev.hasFDerivAt.comp z (φDD.comp z H.hasFDerivAt)
  have mixed (a : Ang) : dJ (1,0) (0,a) = fderiv ℝ V z a := by
    have S : IsSymmSndFDerivAt ℝ φ (0,z) :=
      φC.isSymmSndFDerivAt (by norm_num [minSmoothness])
    rw [dV.fderiv]
    exact S.eq ((1 : ℝ),(0 : Ang)) ((0 : ℝ),a)
  have Jtime (a : Ang) : HasDerivAt (fun t : ℝ => fderiv ℝ φ (t,z) (0,a))
      (fderiv ℝ V z a) 0 := by
    rw [←mixed a]
    simpa only [map_zero,add_zero] using
      dtJ.clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ),a))
  have dG₀ : HasFDerivAt γ (fderiv ℝ γ z) (φ ((0 : ℝ),z)) := by
    rw [p₀]
    exact γC.hasFDerivAt
  have dG : HasDerivAt (fun t : ℝ => γ (φ (t,z))) (fderiv ℝ γ z (V z)) 0 :=
    sameTimePathDerivative (E := Ang) (F := Form)
      γ (fun t : ℝ => φ (t,z)) 0 (fderiv ℝ γ z) (V z) dG₀ dF
  have gIsometryDifferentiated := (dG.clm_apply (Jtime v)).clm_apply (Jtime w)
  have gConstant :
      HasDerivAt (fun t : ℝ => γ (φ (t,z)) (fderiv ℝ φ (t,z) (0,v)) (fderiv ℝ φ (t,z) (0,w))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (γ z v w)).congr_of_eventuallyEq preserved
  have eq := gIsometryDifferentiated.unique gConstant
  have jv : fderiv ℝ φ ((0 : ℝ),z) ((0 : ℝ),v) = v := J₀ v
  have jw : fderiv ℝ φ ((0 : ℝ),z) ((0 : ℝ),w) = w := J₀ w
  refine ⟨dV.differentiableAt,?_⟩
  simpa only [p₀,jv,jw,add_apply] using eq


end GeneralChart

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "Gram" => E₂ →L[ℝ] E₂ →L[ℝ] ℝ

abbrev c30rTod5ExactAngularAxis (i : Fin 2) : E₂ := knActualAngularAxis i

private theorem writtenAngularEvaluation {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : F →L[ℝ] G) (f : E → F) (x : E) (J : E →L[ℝ] F)
    (h : HasFDerivAt f J x) :
    HasFDerivAt (fun y => T (f y)) (T.comp J) x :=
  T.hasFDerivAt.comp x h

private theorem exactAngularExpansion (z : E₂) :
    z = z 0 • c30rTod5ExactAngularAxis 0 + z 1 • c30rTod5ExactAngularAxis 1 := by
  ext i
  fin_cases i <;> simp [c30rTod5ExactAngularAxis,knActualAngularAxis,PiLp.add_apply,PiLp.smul_apply]

/-- On the same convex part of the physical angular isometry chart use its
own measured Gram and exact flow velocity, not supplied coordinate Killing
rows. The actual two-coordinate area primitive follows in that same room. -/
theorem c30rTod5_the_same_actual_smooth_angular_isometry_builds_its_own_native_killing_room_and_area_primitive
    (U : Set E₂) (OU : IsOpen U) (CU : Convex ℝ U)
    (φ : ℝ × E₂ → E₂) (γ : E₂ → Gram)
    (hφ : ∀ z∈U, ContDiffAt ℝ 2 φ (0,z))
    (hγ : ∀ z∈U, DifferentiableAt ℝ γ z)
    (sym : ∀ z∈U, ∀ v w, γ z v w = γ z w v)
    (det : ∀ z∈U, 0<γ z (c30rTod5ExactAngularAxis 0) (c30rTod5ExactAngularAxis 0) *
      γ z (c30rTod5ExactAngularAxis 1) (c30rTod5ExactAngularAxis 1) - (γ z (c30rTod5ExactAngularAxis 0) (c30rTod5ExactAngularAxis 1))^2)
    (φ₀ : ∀ z∈U,(fun y : E₂ => φ (0,y)) =ᶠ[𝓝 z] id)
    (iso : ∀ z∈U,∀ v w : E₂,∀ᶠ t : ℝ in 𝓝 0,
      γ (φ (t,z)) (fderiv ℝ φ (t,z) (0,v)) (fderiv ℝ φ (t,z) (0,w)) = γ z v w) :
    ∃ R : KNActualHorizonAngularKillingRoom U,
      (∀ z : E₂,
        R.E z = γ z (c30rTod5ExactAngularAxis 0) (c30rTod5ExactAngularAxis 0) ∧
        R.F z = γ z (c30rTod5ExactAngularAxis 0) (c30rTod5ExactAngularAxis 1) ∧
        R.G z = γ z (c30rTod5ExactAngularAxis 1) (c30rTod5ExactAngularAxis 1) ∧
        (R.u z,R.v z) = ((c30rTod5PhysicalChartAngularVelocity φ z) 0,
                         (c30rTod5PhysicalChartAngularVelocity φ z) 1)) ∧
      ∃ A : E₂ → ℝ,∀ z∈U,HasFDerivAt A (knActualHorizonRoomAreaCovector R z) z := by
  let J := c30rTod5ExactAngularAxis
  let V := c30rTod5PhysicalChartAngularVelocity φ
  let Q (i j : Fin 2) := fun z : E₂ => γ z (J i) (J j)
  let v (i : Fin 2) := fun z : E₂ => V z i
  let pr (i : Fin 2) : E₂ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  let ev (i j : Fin 2) : Gram →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (J j)).comp (ContinuousLinearMap.apply ℝ (E₂ →L[ℝ] ℝ) (J i))
  have QF (i j : Fin 2) (z : E₂) (Z : z∈U) :
      HasFDerivAt (Q i j) ((ev i j).comp (fderiv ℝ γ z)) z := by
    exact writtenAngularEvaluation (E := E₂) (F := Gram) (G := ℝ)
      (ev i j) γ z (fderiv ℝ γ z) (hγ z Z).hasFDerivAt
  have QD (i j : Fin 2) (z : E₂) (Z : z∈U) : DifferentiableAt ℝ (Q i j) z :=
    (QF i j z Z).differentiableAt
  have VD (z : E₂) (Z : z∈U) : DifferentiableAt ℝ V z :=
    (c30rTod5_the_actual_angular_chart_action_gives_its_velocity_first_jet_and_the_true_metric_Killing_identity
      φ γ z (J 0) (J 0) (hφ z Z) (hγ z Z) (φ₀ z Z) (iso z Z (J 0) (J 0))).1
  have vF (i : Fin 2) (z : E₂) (Z : z∈U) :
      HasFDerivAt (v i) ((pr i).comp (fderiv ℝ V z)) z := by
    change HasFDerivAt ((pr i : E₂ → ℝ) ∘ V) ((pr i).comp (fderiv ℝ V z)) z
    exact (pr i).hasFDerivAt.comp z (VD z Z).hasFDerivAt
  have vD (i : Fin 2) (z : E₂) (Z : z∈U) : DifferentiableAt ℝ (v i) z :=
    (vF i z Z).differentiableAt
  let R : KNActualHorizonAngularKillingRoom U :=
    { E := Q 0 0, F := Q 0 1, G := Q 1 1, u := v 0, v := v 1
      good := det
      ed := fun z Z => (QD 0 0 z Z).differentiableWithinAt
      fd := fun z Z => (QD 0 1 z Z).differentiableWithinAt
      gd := fun z Z => (QD 1 1 z Z).differentiableWithinAt
      ud := fun z Z => (vD 0 z Z).differentiableWithinAt
      vd := fun z Z => (vD 1 z Z).differentiableWithinAt
      killing := by
        intro z Z
        let d := fun f i => knActualAngularPartial f z i
        let B := γ z
        have readQ (i j : Fin 2) (y : E₂) :
            fderiv ℝ (Q i j) z y = fderiv ℝ γ z y (J i) (J j) := by
          rw [(QF i j z Z).fderiv]
          rfl
        have readV (i j : Fin 2) : d (v j) i = (fderiv ℝ V z (J i)) j := by
          change fderiv ℝ (v j) z (J i) = _
          rw [(vF j z Z).fderiv]
          rfl
        have lin (K : E₂ →L[ℝ] ℝ) (a : E₂) :
            K a = a 0*K (J 0)+a 1*K (J 1) := by
          conv_lhs => rw [exactAngularExpansion a]
          simp only [J,map_add,map_smul,smul_eq_mul]
        have first (i j : Fin 2) :
            fderiv ℝ γ z (V z) (J i) (J j) =
              v 0 z*d (Q i j) 0+v 1 z*d (Q i j) 1 := by
          rw [show d (Q i j) 0=fderiv ℝ (Q i j) z (J 0) from rfl,
            show d (Q i j) 1=fderiv ℝ (Q i j) z (J 1) from rfl]
          rw [←readQ i j (V z)]
          exact lin (fderiv ℝ (Q i j) z) (V z)
        have left (i j : Fin 2) :
            B (fderiv ℝ V z (J i)) (J j) =
              d (v 0) i*Q 0 j z+d (v 1) i*Q 1 j z := by
          rw [readV i 0,readV i 1]
          let evj : (E₂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (J j)
          exact lin (evj.comp B) (fderiv ℝ V z (J i))
        have right (i j : Fin 2) :
            B (J i) (fderiv ℝ V z (J j)) =
              Q i 0 z*d (v 0) j+Q i 1 z*d (v 1) j := by
          rw [readV j 0,readV j 1]
          calc
            _=(fderiv ℝ V z (J j)) 0*Q i 0 z+(fderiv ℝ V z (J j)) 1*Q i 1 z :=
              lin (B (J i)) (fderiv ℝ V z (J j))
            _=_ := by ring
        have row (i j : Fin 2) :=
          (c30rTod5_the_actual_angular_chart_action_gives_its_velocity_first_jet_and_the_true_metric_Killing_identity
            φ γ z (J i) (J j) (hφ z Z) (hγ z Z) (φ₀ z Z) (iso z Z (J i) (J j))).2
        have line (i j : Fin 2) :
            v 0 z*d (Q i j) 0+v 1 z*d (Q i j) 1+
              (d (v 0) i*Q 0 j z+d (v 1) i*Q 1 j z)+
              (Q i 0 z*d (v 0) j+Q i 1 z*d (v 1) j)=0 := by
          have H := row i j
          change fderiv ℝ γ z (V z) (J i) (J j) +
            B (fderiv ℝ V z (J i)) (J j) + B (J i) (fderiv ℝ V z (J j))=0 at H
          rwa [first i j,left i j,right i j] at H
        have same : Q 1 0 z=Q 0 1 z := sym z Z (J 1) (J 0)
        have q00 := line 0 0
        have q01 := line 0 1
        have q11 := line 1 1
        rw [same] at q00 q11
        exact ⟨by linear_combination q00,by linear_combination q01,by linear_combination q11⟩ }
  exact ⟨R,fun _=>⟨rfl,rfl,rfl,rfl⟩,
    kn_actual_the_measured_nonround_metric_and_its_own_angular_Killing_field_construct_a_genuine_area_potential_in_their_original_convex_room OU CU R⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_smooth_angular_isometry_builds_its_own_native_killing_room_and_area_primitive