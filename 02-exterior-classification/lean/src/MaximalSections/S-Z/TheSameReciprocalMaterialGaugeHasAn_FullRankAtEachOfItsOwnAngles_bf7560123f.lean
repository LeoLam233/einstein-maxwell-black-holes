import C30RTod5AReciprocalPhysicalNormalGaugeKeepsTheExactNativeCrossPairingAndAngularColumnsAtTheCompletedOriginR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => C30RTod5BalancedNormalCoord
local notation "Ω" => (ℝ×ℝ)

/-- The inverse is evaluated in the very same two angular coordinates.
In particular a reciprocal gauge or a reversal of the two null columns
does not reduce the rank of the physical writer at positive radius. -/
theorem c30rTod5_the_true_reciprocal_material_normal_gauge_keeps_full_coordinate_rank_everywhere_in_its_native_angle_room
    (up:Bool)(a:Ω→ℝ)(V:Set Ω)(Vo:IsOpen V)
    (As:ContDiffOn ℝ ∞ a V)(Ap:∀y∈V,0<a y) :
    ∀z:E,z.2.2∈V→Injective (fderiv ℝ (c30rTod5ReciprocalFermiCoordinate up a) z) := by
  intro z hz
  let Z:=c30rTod5ReciprocalFermiCoordinate up a
  let y:SpaceTimeModel→Ω:=fun p=>(p 2,p 3)
  let R:SpaceTimeModel→E:=fun p=>
    ((if up then p 0 else p 1)/a (y p),((if up then p 1 else p 0)*a (y p),y p))
  obtain ⟨smooth,rows⟩:=c30rTod5_the_two_named_original_signed_normal_coordinates_keep_their_literal_positive_germ_and_smooth_reciprocal_gauge up a V Vo As Ap
  have isY:Continuous (fun z:E=>z.2.2):=continuous_snd.comp continuous_snd
  have subj:IsOpen ((fun z:E=>z.2.2) ⁻¹' V):=Vo.preimage isY
  have dz:ContDiffAt ℝ ∞ Z z:=smooth.contDiffAt (subj.mem_nhds hz)
  have yz:y (Z z)=z.2.2:=(rows z).2.2
  have proj(i:Fin 4):ContDiff ℝ ∞ (fun p:SpaceTimeModel=>p i):=
    (PiLp.proj (𝕜:=ℝ) 2 (fun _:Fin 4=>ℝ) i).contDiff
  have ys:ContDiff ℝ ∞ y:=(proj 2).prodMk (proj 3)
  have ay:ContDiffAt ℝ ∞ (a∘y) (Z z):=
    ((As.contDiffAt (Vo.mem_nhds (yz.symm ▸ hz))).comp (Z z) ys.contDiffAt)
  have AZ:0<a (y (Z z)):=yz.symm ▸ Ap _ hz
  have ra:ContDiffAt ℝ ∞ (fun p:SpaceTimeModel=>if up then p 0 else p 1) (Z z):=by
    cases up <;> simp only [Bool.false_eq_true,if_false,if_true] <;> apply ContDiff.contDiffAt <;> exact proj _
  have rb:ContDiffAt ℝ ∞ (fun p:SpaceTimeModel=>if up then p 1 else p 0) (Z z):=by
    cases up <;> simp only [Bool.false_eq_true,if_false,if_true] <;> apply ContDiff.contDiffAt <;> exact proj _
  have dr:ContDiffAt ℝ ∞ R (Z z):=(ra.div ay AZ.ne').prodMk ((rb.mul ay).prodMk ys.contDiffAt)
  have same:R∘Z=ᶠ[𝓝 z]id:=by
    filter_upwards [subj.mem_nhds hz] with u uV
    have ap:0<a u.2.2:=Ap _ uV
    obtain ⟨A,B,Y⟩:=rows u
    change R (Z u)=u
    change ((if up then Z u 0 else Z u 1)/a (y (Z u)),
      ((if up then Z u 1 else Z u 0)*a (y (Z u)),y (Z u)))=u
    change y (Z u)=u.2.2 at Y
    rw [A,B,Y]
    cases up <;> simp only [Bool.false_eq_true,if_false,if_true,mul_div_cancel_right₀ _ ap.ne',
      mul_assoc,inv_mul_cancel₀ ap.ne',mul_one,Prod.mk.eta]
  let j:=fderiv ℝ Z z
  let k:=fderiv ℝ R (Z z)
  have comp:=fderiv_comp z (dr.differentiableAt (by simp)) (dz.differentiableAt (by simp))
  rw [same.fderiv_eq,fderiv_id] at comp
  have left:LeftInverse k j:=fun v=>congrArg (fun A:E→L[ℝ]E=>A v) comp.symm
  exact left.injective

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_true_reciprocal_material_normal_gauge_keeps_full_coordinate_rank_everywhere_in_its_native_angle_room
