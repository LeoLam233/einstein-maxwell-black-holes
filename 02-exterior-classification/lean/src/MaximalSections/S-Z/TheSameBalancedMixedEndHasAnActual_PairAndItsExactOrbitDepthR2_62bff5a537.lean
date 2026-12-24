import C30RSeatEndsTheZeroTimeInverseOfThisSameCountedAngularComponentRealizesItsOriginalAngularInvariantRadialClockCorrectionAndRadiusAsActualScalarsOnTheEntireStationarySaturationR2
import C30RTod5TheSameCountedPhysicalEndWriterCoversEveryEventOfItsOwnStationarySaturatedDeepLogRoomR3
import Mathlib.Topology.Order.IntermediateValue

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds WedgeEdge ClassificationInput
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

/-- A variable time correction on a genuine angular flow is onto
along each original angular orbit as soon as the correction is
continuous and bounded. This does not assert that it preserves angle
labels, is differentiable, or has a local inverse. -/
theorem c30rTod5_a_bounded_continuous_original_stationary_angular_recut_reaches_every_actual_angle
    {C:Type*} [TopologicalSpace C] [CompactSpace C]
    (P:StationaryFlow C) (l:C→ℝ) (lc:Continuous l)
    (Psm:∀y,Continuous (fun t:ℝ=>P.eval t y)) :
    Surjective (fun y=>P.eval (-l y) y) := by
  intro y
  obtain ⟨z,_,zmax⟩:=(isCompact_univ : IsCompact (univ:Set C)).exists_isMaxOn
    ⟨y,mem_univ _⟩ lc.continuousOn.abs
  let B:=|l z|+1
  have bp:0<B := by dsimp [B];positivity
  let f:=fun t:ℝ=>t-l (P.eval t y)
  have fc:Continuous f:=continuous_id.sub (lc.comp (Psm y))
  have ll(t:ℝ):|l (P.eval t y)|≤|l z| := zmax (mem_univ _)
  have n:f (-B)≤0 := by
    have bound:= (abs_le.mp (ll (-B))).1
    change -B-l (P.eval (-B) y)≤0
    dsimp only [B]
    linarith only [bound]
  have p:0≤f B := by
    have bound:= (abs_le.mp (ll B)).2
    change 0≤B-l (P.eval B y)
    dsimp only [B]
    linarith only [bound]
  obtain ⟨t,_,ft⟩:=intermediate_value_Icc
    ((neg_nonpos.mpr bp.le).trans bp.le) fc.continuousOn (show (0:ℝ)∈Icc (f (-B)) (f B) from ⟨n,p⟩)
  refine ⟨P.eval t y,?_⟩
  change P.eval (-l (P.eval t y)) (P.eval t y)=y
  have a : -l (P.eval t y)+t=0 := by
    change t-l (P.eval t y)=0 at ft
    linarith only [ft]
  rw [←P.add,a,P.zero]

private theorem c30rTod5_the_actual_positive_normal_pair_is_its_exact_product_radius_and_log_ratio
    (κ A B:ℝ) (k:0<κ) (ap:0<A) (bp:0<B) :
    let r:=Real.sqrt (A*B)
    let s:=(Real.log A-Real.log B)/(2*κ)
    0<r ∧ r*Real.exp (κ*s)=A ∧ r*Real.exp (-(κ*s))=B := by
  intro r s
  have rp:0<r:=Real.sqrt_pos.2 (mul_pos ap bp)
  have logs : Real.log r=(Real.log A+Real.log B)/2 := by
    dsimp only [r]
    rw [Real.log_sqrt (mul_pos ap bp).le,Real.log_mul ap.ne' bp.ne']
  have t:κ*s=(Real.log A-Real.log B)/2 := by
    dsimp only [s]
    field_simp [k.ne']
  refine ⟨rp,?_ ,?_⟩
  · calc
      r*Real.exp (κ*s)=Real.exp (Real.log r+κ*s) := by rw [Real.exp_add,Real.exp_log rp]
      _=Real.exp (Real.log A) := congrArg Real.exp (by rw [logs,t];ring)
      _=A := Real.exp_log ap
  · calc
      r*Real.exp (-(κ*s))=Real.exp (Real.log r+ -(κ*s)) := by rw [Real.exp_add,Real.exp_log rp]
      _=Real.exp (Real.log B) := congrArg Real.exp (by rw [logs,t];ring)
      _=B := Real.exp_log bp

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The single old counted reference has a possibly variable angular
phase at its zero time. A continuous (not necessarily smooth) original
phase is enough for every material positive normal pair to read the
same genuine global affine time. The actual stationary flow and the
same quotient chart supply the time and radius, so raw normal-axis
coordinates only serve as true physical readings, not new inputs. -/
theorem c30rTod5_the_original_balanced_mixed_material_writer_produces_one_affine_clock_and_reads_the_exact_log_ratio_at_every_actual_positive_normal_pair
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet) (D:PhysicalReferenceForOneOriginalMark R c)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (b:ℝ) (bp:0<b) (ba:b<D.a)
    (target:e.target=Ioi (-Real.log b)×ˢ(univ:Set ↥c.val))
    (read:∀s,-Real.log b<s→∀y:↥c.val,∃ r:↥(Ioo (0:ℝ) D.a),
      r.val=Real.exp (-s) ∧ e.symm (s,y)=D.b (r,y))
    (κ:ℝ) (kp:0<κ) (l:↥c.val→ℝ) (lc:Continuous l)
    (cont:∀y,Continuous (fun t:ℝ=>D.P.eval t y))
    (G:ℝ→ℝ→↥c.val→M)
    (orbit:∀ (r:↥(Ioo (0:ℝ) D.a)) (y:↥c.val),∃ j:H.actualOutsideOpen,
      D.b (r,y)=H.actualOrbitProjection j ∧
      ∀ s:ℝ,
        G (r.val*Real.exp (κ*s)) (r.val*Real.exp (-(κ*s))) (D.P.eval (s-l y/κ) y)
          = H.flow.eval (s-l y/κ) j.val) :
    ∃ (t ρ:M→ℝ) (w:ℝ),0<w ∧ w≤b ∧
      (∀p∈H.outside,∀s,t (H.flow.eval s p)=s+t p ∧ ρ (H.flow.eval s p)=ρ p) ∧
      (∀p:H.actualOutsideOpen,ρ p.val=Real.exp (-(e (H.actualOrbitProjection p)).1)) ∧
      (∀ A B:ℝ,0<A→0<B→Real.sqrt (A*B)<w→∀y:↥c.val,
        G A B y∈H.outside ∧ ρ (G A B y)=Real.sqrt (A*B) ∧
        t (G A B y)=(Real.log A-Real.log B)/(2*κ)) ∧
      ∀ p:H.actualOutsideOpen,H.actualOrbitProjection p∈e.source→
        Real.exp (-(e (H.actualOrbitProjection p)).1)<w→
        ∃ (r s:ℝ) (y:↥c.val),
          r=Real.exp (-(e (H.actualOrbitProjection p)).1) ∧ 0<r ∧ r<w ∧
          p.val=G (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) y := by
  classical
  letI : CompactSpace ↥c.val := by
    obtain ⟨x,hx⟩:=c.property
    exact isCompact_iff_compactSpace.mp (hx ▸
      ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x).2.1)
  let P:=D.P
  let ψ(y:↥c.val):↥c.val := P.eval (-(l y/κ)) y
  have onto : Surjective ψ :=
    c30rTod5_a_bounded_continuous_original_stationary_angular_recut_reaches_every_actual_angle
      P (fun y=>l y/κ) (lc.div_const κ) cont
  let W (r s:ℝ)(y:↥c.val): M :=
    G (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) (P.eval (s-l y/κ) y)
  let J (r:ℝ)(z:ℝ×↥c.val) : M := W r z.1 (P.eval (-z.1) z.2)
  have extTime (r:↥(Ioo (0:ℝ) D.a)) (y:↥c.val) :
      ∃ j:H.actualOutsideOpen,D.b (r,y)=H.actualOrbitProjection j ∧
        ∀ s,W r.val s y=H.flow.eval (s-l y/κ) j.val := orbit r y
  have base : ∀z:↥(Ioo (0:ℝ) D.a)×↥c.val,∃h:J z.1.val (0,z.2)∈H.outside,
      D.b z=H.actualOrbitProjection ⟨J z.1.val (0,z.2),h⟩ := by
    rintro ⟨r,y⟩
    obtain ⟨j,qj,rr⟩:=extTime r y
    have w0:J r.val (0,y)=W r.val 0 y:=by change W r.val 0 (P.eval (-0) y)=_;rw [neg_zero,P.zero]
    have wr := (w0.trans (rr 0))
    have h:J r.val (0,y)∈H.outside:=wr.symm ▸ H.outside_stationary (0-l y/κ) j.property
    refine ⟨h,qj.trans ?_⟩
    exact Quotient.sound ⟨0-l y/κ,wr.symm⟩
  have flow : ∀r∈Ioo (0:ℝ) D.a,∀z:ℝ×↥c.val,∀t,
      J r (z.1+t,P.eval t z.2)=H.flow.eval (orientedStationaryTime true t) (J r z) := by
    intro r rr z t
    have re : P.eval (-(z.1+t)) (P.eval t z.2)=P.eval (-z.1) z.2 := by
      rw [←P.add,show -(z.1+t)+t= -z.1 by ring]
    let y:=P.eval (-z.1) z.2
    obtain ⟨j,_,Wj⟩:=extTime ⟨r,rr⟩ y
    change W r (z.1+t) (P.eval (-(z.1+t)) (P.eval t z.2))=H.flow.eval t (W r z.1 y)
    rw [re,show P.eval (-z.1) z.2=y from rfl,Wj,Wj,←H.flow.add]
    rw [show z.1+t-l y/κ=t+(z.1-l y/κ) by ring]
  obtain ⟨t,ρ,u,up,aff,depth,phys⟩ :=
    the_same_actual_counted_gaussian_writer_realizes_its_invariant_angular_radial_clock_correction_and_its_unchanged_material_radius_on_the_full_stationary_orbits
      R c D e b bp ba target read J base true D.a (bp.trans ba) flow (fun _ _=>0) (fun _ _ _=>rfl)
  let w:=min u b
  have wp:0<w:=lt_min up bp
  have pay(r:ℝ)(rr:r∈Ioo (0:ℝ) w)(s:ℝ)(y:↥c.val):
      W r s y∈H.outside ∧ ρ (W r s y)=r ∧ t (W r s y)=s := by
    obtain ⟨j,_,hw⟩:=extTime ⟨r,rr.1,(rr.2.trans_le (min_le_right _ _)).trans ba⟩ y
    have m : W r s y∈H.outside := (hw s).symm ▸ H.outside_stationary (s-l y/κ) j.property
    have re : J r (s,P.eval s y)=W r s y := by
      change W r s (P.eval (-s) (P.eval s y))=_
      rw [←P.add,neg_add_cancel,P.zero]
    have pp:=phys r ⟨rr.1,rr.2.trans_le (min_le_left _ _)⟩ s (P.eval s y)
    rw [re] at pp
    exact ⟨m,pp.1,by simpa [orientedStationaryTime] using pp.2⟩
  refine ⟨t,ρ,w,wp,min_le_right _ _,aff,depth,?_,?_⟩
  · intro A B ap bp' rw y
    let r:=Real.sqrt (A*B)
    let s:=(Real.log A-Real.log B)/(2*κ)
    obtain ⟨rp,Ar,Br⟩:=c30rTod5_the_actual_positive_normal_pair_is_its_exact_product_radius_and_log_ratio κ A B kp ap bp'
    obtain ⟨y₀,yy⟩:=onto (P.eval (-s) y)
    have Y : P.eval (s-l y₀/κ) y₀=y := by
      rw [show s-l y₀/κ=s+ -(l y₀/κ) by ring,P.add,show P.eval (-(l y₀/κ)) y₀=ψ y₀ from rfl,yy,←P.add,add_neg_cancel,P.zero]
    have exactEvent : W r s y₀=G A B y := by dsimp only [W];rw [Y,Ar,Br]
    exact exactEvent ▸ pay r ⟨rp,rw⟩ s y₀
  · intro p Pp rp
    obtain ⟨rs,s,y,Y,_⟩ :=
      c30rTod5_every_original_event_over_the_actual_counted_deep_log_collar_is_the_same_material_writer_at_its_native_positive_radius
        R c D e b w bp (min_le_right _ _) D.a ((min_le_right _ _).trans ba.le) target read J base true flow p Pp rp
    exact ⟨Real.exp (-(e (H.actualOrbitProjection p)).1),s,
      P.eval (s-l (P.eval (-s) y)/κ) (P.eval (-s) y),rfl,rs.1,rs.2,Y.symm⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_bounded_continuous_original_stationary_angular_recut_reaches_every_actual_angle
#print axioms EMClassification.Tod4.c30rTod5_the_original_balanced_mixed_material_writer_produces_one_affine_clock_and_reads_the_exact_log_ratio_at_every_actual_positive_normal_pair
