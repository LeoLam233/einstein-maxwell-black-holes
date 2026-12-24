import C30RSeatEndsMarkedBoost
import C30RSeatEndsTheOriginalCompactNormalStripsForceUniformForwardBoostEscape
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- For a compact invariant collection of true separated origins, pointwise
native tubes along the real section of the physical normal bundle suffice.
Compactness chooses ONE positive radius for the entire two-sided time strip.
At that radius the all-time comparison is exact: it is the original stationary
translation of the original normal exponential, obtained from a true flight,
not a postulated flow in an abstract extension of the interior. -/
theorem each_genuinely_compact_material_component_with_its_local_physical_logarithmic_tubes_forces_the_uniform_forward_escape_of_its_actual_measured_stationary_boost
    (H:ClassificationInput (M:=M) (S:=S))(x:SpaceModel)(xR:H.R<‖x‖)
    (K:Set H.originalPhysicalSeparatedDoubleSurface)(compact:IsCompact K)(connected:IsConnected K)
    (invariant:∀s m,m∈K→H.originalDoubleKillingLabel s m∈K)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (scale:H.originalPhysicalSeparatedDoubleSurface→ℝ)(sp:∀m,0<scale m):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let C:=↥K;let q:=fun m:X=>m.val.point
    let P:=H.originalDoubleKillingLabel;let PC:=fun (s:ℝ)(m:C)=>(⟨P s m.val,invariant s _ m.property⟩:C)
    let k:=fun m:X=>(B m).gaugedOutgoing (scale m);let n:=fun m:X=>(B m).gaugedIncoming (scale m)
    let a:=fun (s:ℝ)(m:X)=>2*H.g (q (P s m)) (H.framePush s (q m) (k m)) (n (P s m))
    let b:=fun (s:ℝ)(m:C)=>Real.log (a s m.val)
    let phase:=originalCornerNormalPhase q k n
    let F:=fun (r:ℝ)(w:ℝ×C)=>H.actualExpBase (phase w.2.val (r*Real.exp w.1) (r*Real.exp (-w.1)))
    (∀s,Continuous (b s))→
    (∀L:ℝ,0<L→∀m:C,∀ᶠ z:ℝ×C in 𝓝 (0,m),0<z.1→
      (∃v,H.Flight 1 (phase z.2.val z.1 z.1) v) ∧
      ∀t∈Icc (-L) L,F z.1 (t,z.2)∈H.outside ∧ ContinuousAt (F z.1) (t,z.2) ∧
        MDifferentiableAt RModel STModel (fun s:ℝ=>F z.1 (s,z.2)) t ∧
        FutureCausal H.g H.timeDirection (F z.1 (t,z.2)) (mfderiv RModel STModel (fun s:ℝ=>F z.1 (s,z.2)) t (1:ℝ)))→
    ∀v:ℝ,∃T>0,∀s,T≤s→∀m:C,v<b s m:=by
  classical
  intro X C q P PC k n a b phase F bc supply
  letI :CompactSpace C:=isCompact_iff_compactSpace.mp compact
  letI :ConnectedSpace C:=isConnected_iff_connectedSpace.mp connected
  obtain ⟨_,gain,_,_,_,carry,_⟩:=(every_chosen_physical_registration_has_its_true_all_time_normal_system H B) scale sp
  apply the_actual_original_compact_stationary_normal_strips_escape_uniformly_in_the_outgoing_logarithmic_direction H x xR PC b bc
  intro L Lp
  let I:=Icc (-L) L;let E:Set (ℝ×C):=I×ˢuniv
  let Good:Set (ℝ×C):={z|0<z.1→
    (∃v,H.Flight 1 (phase z.2.val z.1 z.1) v) ∧
    ∀t∈I,F z.1 (t,z.2)∈H.outside ∧ ContinuousAt (F z.1) (t,z.2) ∧
      MDifferentiableAt RModel STModel (fun s:ℝ=>F z.1 (s,z.2)) t ∧
      FutureCausal H.g H.timeDirection (F z.1 (t,z.2)) (mfderiv RModel STModel (fun s:ℝ=>F z.1 (s,z.2)) t (1:ℝ))}
  have core:({0}:Set ℝ)×ˢ(univ:Set C)⊆interior Good:=by
    rintro ⟨r,m⟩ ⟨e,_⟩
    have eq:r=0:=e
    subst r;exact mem_interior_iff_mem_nhds.mpr (supply L Lp m)
  obtain ⟨U,V,uo,_,zero,all,box⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior core
  obtain ⟨δ,dp,rad⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (zero (mem_singleton (0:ℝ))))
  let r:=δ/2
  have rp:0<r:=half_pos dp
  have inside:r∈U:=rad (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos rp];exact half_lt_self dp)
  have ok(m:C):(r,m)∈Good:=interior_subset (box ⟨inside,all (mem_univ m)⟩)
  have acquired(m:C):= (ok m rp).2
  have zeroIn:(0:ℝ)∈I:=⟨by linarith,Lp.le⟩
  let c₀:C:=Classical.ofNonempty
  let d₀:H.actualOutsideOpen:=⟨F r (0,c₀),(acquired c₀ 0 zeroIn).1⟩
  let j:=fun w:ℝ×C=>if h:F r w∈H.outside then (⟨F r w,h⟩:H.actualOutsideOpen) else d₀
  have same(w:ℝ×C)(h:w∈E):(j w).val=F r w:=by
    dsimp only [j];rw [dif_pos (acquired w.2 w.1 h.1).1]
  have cont:ContinuousOn (F r) E:=fun w hw=>(acquired w.2 w.1 hw.1).2.1.continuousWithinAt
  have jc:ContinuousOn j E:=by
    apply continuousOn_iff_continuous_restrict.mpr
    have fc:Continuous (fun w:E=>F r w.val):=continuousOn_iff_continuous_restrict.mp cont
    have eq:E.restrict j=(fun w:E=>(⟨F r w.val,(acquired w.val.2 w.val.1 w.property.1).1⟩:H.actualOutsideOpen)):=funext (fun w=>Subtype.ext (same w.val w.property))
    change Continuous (E.restrict j)
    rw [eq];exact fc.subtype_mk _
  refine ⟨j,jc,?_,?_⟩
  · intro s m h
    rw [same _ ⟨abs_le.mp h,mem_univ _⟩,same _ ⟨zeroIn,mem_univ _⟩]
    obtain ⟨w,fly⟩:=(ok m rp).1
    have moved:=(carry s m.val r r w fly).2
    have pA:0<a s m.val:=(gain s m.val).1
    have e1:Real.exp (b s m)=a s m.val:=Real.exp_log pA
    change H.actualExpBase (phase (P s m.val) (r*Real.exp (b s m)) (r*Real.exp (-b s m)))=H.flow.eval s (H.actualExpBase (phase m.val (r*Real.exp 0) (r*Real.exp (-(0:ℝ)))))
    rw [Real.exp_neg,e1,neg_zero,Real.exp_zero,mul_one,mul_comm r (a s m.val),mul_comm r (a s m.val)⁻¹]
    exact moved
  · intro m t ht c
    let f:=fun u:ℝ=>F r (u,m)
    have germ:c=ᶠ[𝓝 t]f:=by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact same (s,m) ⟨hs,mem_univ _⟩
    have jet:=acquired m t (Ioo_subset_Icc_self ht)
    have md:MDifferentiableAt RModel STModel c t:=jet.2.2.1.congr_of_eventuallyEq germ
    refine ⟨md,?_⟩
    have eq:(mfderiv RModel STModel c t (1:ℝ):SpaceTimeModel)=(mfderiv RModel STModel f t (1:ℝ):SpaceTimeModel):=
      congrArg (fun L:ℝ→L[ℝ]SpaceTimeModel=>L 1) germ.mfderiv_eq
    change FutureCausal H.g H.timeDirection (c t) (mfderiv RModel STModel c t (1:ℝ))
    let FC : M → SpaceTimeModel → Prop := fun p v=>FutureCausal H.g H.timeDirection p v
    change FC (c t) (mfderiv RModel STModel c t (1:ℝ))
    exact (congrArg₂ FC germ.self_of_nhds eq).mpr jet.2.2.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_genuinely_compact_material_component_with_its_local_physical_logarithmic_tubes_forces_the_uniform_forward_escape_of_its_actual_measured_stationary_boost
