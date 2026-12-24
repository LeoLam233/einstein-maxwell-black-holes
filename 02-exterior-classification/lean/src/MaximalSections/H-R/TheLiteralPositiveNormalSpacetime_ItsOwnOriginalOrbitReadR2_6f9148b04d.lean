import C30RTod5TheRealTwoAxisFlightReadsTheOldStationaryProductAsTheVerySameSignedRindlerTransitionOnAnOpenGerm

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap C30RSeatEnds
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M] [TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (OrbitSpace H.flow H.outside)

/-- All the requirements for the actual local two-normal flight hold
on a neighborhood of the same positive material point. The only open
identity retained as an input is the already proved literal inverse of
the selected signed quotient chart. No differential inverse or
extension of the physical ambient point outside the DOC is used. -/
theorem c30rTod5_a_true_signed_quotient_inverse_and_one_actual_positive_normal_center_pay_the_whole_original_rindler_spacetime_germ
    {C K:Type*}[TopologicalSpace C][TopologicalSpace K]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×C))
    (l:ℝ)(mark:C≃ₜK)(G:Ω×K→M)(κ η:ℝ)(P:StationaryFlow C)
    (PC:Continuous (fun w:ℝ×C=>P.eval w.1 w.2))
    (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (G ((r,r),mark y))=
        G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y)))
    (event:∀s>l,∀y:C,(N.product (0,e.symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y))
    (c:K)(A:OriginalCountedPhysicalRindlerPatch H G κ c)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(rad:ℝ→ℝ)(q:SpaceModel→Q)(b:ℝ)(y:C)
    (r:ℝ)(rb:rad b=r)(rC:ContinuousAt rad b)(rp:r∈Ioo (0:ℝ) η)
    (deep:l < -Real.log r)(ys:mark y∈A.θ.source):
    let θ:=A.θ (mark y)
    let x:=actualAxisRepack.symm (0,L (b,θ))
    let a:=c30rTod5CanonicalTravelSlots.symm (r,r,θ)
    let R:=c30rTod5AbsoluteStationarySignedTravelSlots L
    let angle(t:ℝ×Ω):Ω:=A.θ (mark (P.eval t.1 (mark.symm (A.θ.symm t.2))))
    let F:=c30rTod5LiteralSignedMixedRindlerTransition L κ rad angle
    let V(z:E):M:=(N.product ((R z).1,q (actualAxisRepack z).2)).val
    a∈A.O →
    (∀ᶠ z:E in 𝓝 x,
      q (actualAxisRepack z).2=e.symm (-Real.log (rad (R z).2.1),mark.symm (A.θ.symm (R z).2.2))) →
    V=ᶠ[𝓝 x] (A.X∘F) :=by
  intro θ x a R angle F V aO qr
  have R₀:R x=(0,(b,θ)):=by
    change ((actualAxisRepack x).1,L.symm (actualAxisRepack x).2)=_
    unfold x
    rw [ContinuousLinearEquiv.apply_symm_apply,L.symm_apply_apply]
  let t(z:E):ℝ:=(R z).1
  let v(z:E):ℝ:=rad (R z).2.1
  let h(z:E):Ω:=(R z).2.2
  let yy(z:E):C:=mark.symm (A.θ.symm (h z))
  let m(z:E):K:=mark (P.eval (t z) (yy z))
  have t₀:t x=0:=congrArg Prod.fst R₀
  have b₀:(R x).2.1=b:=congrArg (fun z:ℝ×ℝ×Ω=>z.2.1) R₀
  have h₀:h x=θ:=congrArg (fun z:ℝ×ℝ×Ω=>z.2.2) R₀
  have v₀:v x=r:=by change rad (R x).2.1=_;rw [b₀,rb]
  have yy₀:yy x=y:=by
    change mark.symm (A.θ.symm (h x))=_
    rw [h₀,show θ=A.θ (mark y) from rfl,A.θ.left_inv ys,mark.symm_apply_apply]
  have m₀:m x=mark y:=by change mark (P.eval (t x) (yy x))=_;rw [t₀,yy₀,P.zero]
  have tc:Continuous t:=continuous_fst.comp R.continuous
  have hc:Continuous h:=continuous_snd.comp (continuous_snd.comp R.continuous)
  have bc:Continuous (fun z:E=>(R z).2.1):=continuous_fst.comp (continuous_snd.comp R.continuous)
  have bv:ContinuousAt rad ((R x).2.1):=by rw [b₀];exact rC
  have vc:ContinuousAt v x:=ContinuousAt.comp (g:=rad) (f:=fun z:E=>(R z).2.1) bv bc.continuousAt
  have hs:h x∈A.θ.target:=by rw [h₀];exact A.θ.map_source ys
  have yyc:ContinuousAt yy x:=
    mark.symm.continuous.continuousAt.comp ((A.θ.continuousAt_symm hs).comp hc.continuousAt)
  have mc:ContinuousAt m x:=
    mark.continuous.continuousAt.comp (PC.continuousAt.comp (tc.continuousAt.prodMk yyc))
  have θc:ContinuousAt (fun z:E=>A.θ (m z)) x:=
    (A.θ.continuousAt (m₀.symm ▸ ys)).comp mc
  let A₀(z:E):ℝ:=v z*Real.exp (κ*t z)
  let B₀(z:E):ℝ:=v z*Real.exp (-(κ*t z))
  have ac:ContinuousAt A₀ x:=vc.mul (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul tc.continuousAt))
  have bc':ContinuousAt B₀ x:=vc.mul (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul tc.continuousAt).neg)
  have aa:A₀ x=r:=by change v x*Real.exp (κ*t x)=_;rw [v₀,t₀,mul_zero,Real.exp_zero,mul_one]
  have bb:B₀ x=r:=by change v x*Real.exp (-(κ*t x))=_;rw [v₀,t₀,mul_zero,neg_zero,Real.exp_zero,mul_one]
  have fa:F x=a:=by change c30rTod5CanonicalTravelSlots.symm (A₀ x,B₀ x,A.θ (m x))=_;rw [aa,bb,m₀] <;> rfl
  have fc:ContinuousAt F x:=
    c30rTod5CanonicalTravelSlots.symm.continuous.continuousAt.comp (ac.prodMk (bc'.prodMk θc))
  have upper:r<Real.exp (-l):=by
    rw [←Real.log_lt_log_iff rp.1 (Real.exp_pos _),Real.log_exp]
    linarith only [deep]
  apply c30rTod5_the_signed_original_stationary_product_is_the_same_physical_rindler_writer_on_its_whole_positive_germ
    N e l mark G κ η P flight event c A L rad q x
  filter_upwards [vc ((isOpen_Ioo : IsOpen (Ioo (0:ℝ) η)).mem_nhds (v₀.symm ▸ rp)),
    vc (Iio_mem_nhds (v₀.symm ▸ upper)),qr,mc (A.θ.open_source.mem_nhds (m₀.symm ▸ ys)),
    ac ((isOpen_Ioo : IsOpen (Ioo (0:ℝ) η)).mem_nhds (aa.symm ▸ rp)),
    bc' ((isOpen_Ioo : IsOpen (Ioo (0:ℝ) η)).mem_nhds (bb.symm ▸ rp)),
    fc (A.O.isOpen.mem_nhds (fa.symm ▸ aO))] with z vz vz' zz zm za zb zo
  have ql:l < -Real.log (v z):=by
    have q:= (Real.log_lt_log_iff vz.1 (Real.exp_pos (-l))).mpr vz'
    rw [Real.log_exp] at q
    linarith only [q]
  exact ⟨vz,ql,zz,zm,⟨za,zb⟩,zo⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_true_signed_quotient_inverse_and_one_actual_positive_normal_center_pay_the_whole_original_rindler_spacetime_germ
