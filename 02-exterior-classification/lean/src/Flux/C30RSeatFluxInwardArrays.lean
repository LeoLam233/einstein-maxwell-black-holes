import _native_ldh_flux_15.C30RSeatFluxCompatFaceRaise
import _native_ldh_flux_15.C30RSeatFluxEnds

/-! One-sided conormals of an actual horizontal Gram-raised current.
No convergence of an entire triad, of the normal vectors, or of all
Maxwell fields is assumed: covector, three by three metric, and curvature
entries in the single regular chart suffice, together with boundedness
of the electric conormal. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd PairedGeometry SwitchedFlux EMClassification.PairedFlux
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

def finiteRaisedConormal (h:SpinRealMatrix) (d u:Tangent) : ℝ :=
  ∑ i:Ix3,d i*((h⁻¹).mulVec u) i

theorem read_raised_face_conormal (R:ChartBilinear)(J:SpaceModel→L[ℝ]SpaceTimeModel)
    (ℓ Ω:SpaceModel→L[ℝ]ℝ):
    ℓ (actualNativeFiniteFaceRaisedHeight R J Ω) =
      finiteRaisedConormal (actualNativeFiniteFaceGram R (fun i=>J (endUnitAxis i)))
        (fun i=>ℓ (endUnitAxis i)) (fun i=>Ω (endUnitAxis i)) := by
  let v:=actualNativeFiniteFaceRaisedHeight R J Ω
  calc
    _=ℓ (∑ i:Ix3,v i • endUnitAxis i):=congrArg ℓ (sum_smul_endUnitAxis v).symm
    _=_:=by
      simp only [map_sum,map_smul,smul_eq_mul,finiteRaisedConormal]
      exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)

theorem convergent_native_arrays_give_the_raised_conormal
    {U:Type*}{f:Filter U} (h:U→SpinRealMatrix)(d c:U→Tangent)
    (h₀:SpinRealMatrix)(d₀ c₀:Tangent)
    (det:h₀.det≠0)(hl:Tendsto h f (𝓝 h₀))(dl:Tendsto d f (𝓝 d₀))(cl:Tendsto c f (𝓝 c₀)):
    Tendsto (fun y=>finiteRaisedConormal (h y) (d y) (c y)) f (𝓝 (finiteRaisedConormal h₀ d₀ c₀)) := by
  have rin:ContinuousAt Ring.inverse h₀.det:=by
    rw [show (Ring.inverse:ℝ→ℝ)=(fun x:ℝ=>x⁻¹) from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ det
  have inv:Tendsto (fun y=>(h y)⁻¹) f (𝓝 (h₀⁻¹)):=(continuousAt_matrix_inv h₀ rin).tendsto.comp hl
  have ent (i j:Ix3):Tendsto (fun y=>((h y)⁻¹) i j) f (𝓝 (h₀⁻¹ i j)):=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp inv i)) j
  have row (i:Ix3):Tendsto (fun y=>((h y)⁻¹).mulVec (c y) i) f (𝓝 ((h₀⁻¹).mulVec c₀ i)):=by
    simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_three] using
      (((ent i 0).mul (tendsto_pi_nhds.mp cl 0)).add ((ent i 1).mul (tendsto_pi_nhds.mp cl 1))).add
        ((ent i 2).mul (tendsto_pi_nhds.mp cl 2))
  simpa only [finiteRaisedConormal,Fin.sum_univ_three] using
    (((tendsto_pi_nhds.mp dl 0).mul (row 0)).add ((tendsto_pi_nhds.mp dl 1).mul (row 1))).add
      ((tendsto_pi_nhds.mp dl 2).mul (row 2))

/-- Independence from the full electric trace: only the contraction needs be
locally bounded. This is the bound paid by a regular one-sided smooth chart. -/
theorem one_sided_genuine_arrays_pay_the_scalar_flux
    {U:Type*}{f:Filter U} (S:U→ActualPairSlot) (v w e:U→ℝ) (u K:ℝ)
    (h:U→SpinRealMatrix)(d c:U→Tangent)
    (R:ChartBilinear)(J:SpaceModel→L[ℝ]SpaceTimeModel)(ℓ Ω:SpaceModel→L[ℝ]ℝ)
    (sym:∀a b,R a b=R b a)(positive:∀x:SpaceModel,x≠0→0<R (J x) (J x))
    (physical:ℓ (actualNativeFiniteFaceRaisedHeight R J Ω)=0)
    (n:Tendsto (fun y=>(S y).n) f (𝓝 0))
    (vl:Tendsto v f (𝓝 u))(wl:Tendsto w f (𝓝 u))
    (eb:∀ᶠy in f,|e y|≤K)
    (hl:Tendsto h f (𝓝 (actualNativeFiniteFaceGram R (fun i=>J (endUnitAxis i)))))
    (dl:Tendsto d f (𝓝 (fun i=>ℓ (endUnitAxis i))))(cl:Tendsto c f (𝓝 (fun i=>Ω (endUnitAxis i)))):
    Tendsto (fun y=>2*max ((v y)^2-(w y)^2) ((S y).t*((v y)^2+(w y)^2))*e y-
      ((v y)^2+(w y)^2)*finiteRaisedConormal (h y) (d y) (c y)) f (𝓝 0) := by
  let h₀:=actualNativeFiniteFaceGram R (fun i=>J (endUnitAxis i))
  have pd (u:Tangent) (ne:u≠0):0<spinPhysicalQuadratic h₀ u := by
    let a:SpaceModel:=WithLp.toLp 2 u
    have neq:a≠0:=fun h=>ne (congrArg (fun w:SpaceModel=>w.ofLp) h)
    exact (positive a neq).trans_eq (actual_native_the_true_finite_face_written_Gram_reads_the_same_actual_quadratic_on_every_section_tangent R J a)
  have det:=actual_native_spin_h_det_unit h₀ (fun i j=>sym _ _) pd
  have cz:=convergent_native_arrays_give_the_raised_conormal h d c h₀ _ _ det.ne_zero hl dl cl
  rw [read_raised_face_conormal] at physical
  change finiteRaisedConormal h₀ _ _=0 at physical
  rw [physical] at cz
  have tz:Tendsto (fun y=>(S y).t) f (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds n
    · exact Eventually.of_forall (fun y=>(actual_physical_slot_threshold_below_one (S y)).1)
    · exact Eventually.of_forall (fun y=>by
        have ha:=mul_le_mul_of_nonneg_left (S y).δ_lt.le (S y).lapse_nonneg
        have hb:=mul_nonneg (S y).lapse_nonneg (S y).δ_pos.le
        unfold ActualPairSlot.t ActualPairSlot.σ
        linarith only [ha,hb])
  have vp:=vl.pow 2
  have wp:=wl.pow 2
  let t:=fun y=>2*max ((v y)^2-(w y)^2) ((S y).t*((v y)^2+(w y)^2))
  have mx:Tendsto t f (𝓝 0):=by
    simpa only [t,sub_self,zero_mul,max_self,mul_zero] using ((vp.sub wp).max (tz.mul (vp.add wp))).const_mul (2:ℝ)
  have z:Tendsto (fun y=>t y*e y) f (𝓝 0):=by
    have bd:∀ᶠ y in f,‖t y*e y‖≤|t y| * K:=by
      filter_upwards [eb] with y bound
      simpa only [Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_left bound (abs_nonneg (t y))
    exact squeeze_zero_norm' bd (by simpa only [abs_zero,zero_mul] using mx.abs.mul_const K)
  simpa only [t,mul_zero,sub_zero] using z.sub ((vp.add wp).mul cz)

#print axioms read_raised_face_conormal
#print axioms convergent_native_arrays_give_the_raised_conormal
#print axioms one_sided_genuine_arrays_pay_the_scalar_flux
end
end EMClassification.Tod3.C30RSeatFlux
