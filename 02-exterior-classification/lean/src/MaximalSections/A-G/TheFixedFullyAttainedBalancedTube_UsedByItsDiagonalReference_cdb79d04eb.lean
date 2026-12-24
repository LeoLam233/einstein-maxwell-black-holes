import C30RTod5ThePhysicalSignedProductAndItsActualFourOriginColumnsPayTheOpenDiagonalClockPriceInItsOwnAngularChartR10

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology WedgeEdge ClassificationInput Tod4 Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private theorem c30rTod5_lorentz_metric_is_symmetric_at_an_original_event
  (H:ClassificationInput (M:=M) (S:=S))(p:M)(u v:TVec p):
    H.g p u v=H.g p v u:=by
  obtain ⟨L,f⟩:=H.lorentz p
  calc
    _=_:=f u v
    _=_:=by
      symm
      rw [f v u]
      simp only [mul_comm]
 

/-- The model used by the zero-time product may not be chosen again
when paying its temporal cone. Hold the actual transformed pair of
normal legs and angular reference fixed through the whole proof. -/
theorem c30rTod5_the_fixed_actual_signed_wholly_attained_writer_pays_its_own_exterior_deep_clock_with_literal_readers
    {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    {C K ι:Type*}[TopologicalSpace C][CompactSpace C][Nonempty C]
    [TopologicalSpace K][ChartedSpace (ℝ×ℝ) K][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ K]
    (toK:C→K)(cK:Continuous toK)(onto:Surjective toK)
    (P:StationaryFlow C)
    (C₀:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) ι)(i:ι)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×C))
    (room:(C₀.room i:Set (OrbitSpace H.flow H.outside))=e.source)
    (depth:C₀.depth i=fun q=>(e q).1)
    (t ρ:M→ℝ)(κ η:ℝ)(κp:0<κ)(ηp:0<η)
    (G:ℝ→ℝ→C→M)(Y:(ℝ×ℝ)×K→M)
    (q:K→M)(k n:K→SpaceTimeModel)
    (aff:∀ p∈H.outside,∀s,t (H.flow.eval s p)=s+t p ∧ ρ (H.flow.eval s p)=ρ p)
    (dep:∀p:H.actualOutsideOpen,ρ p.val=Real.exp (-(e (H.actualOrbitProjection p)).1))
    (readAll:∀ A B':ℝ,0<A→0<B'→Real.sqrt (A*B')<η→∀y:C,
        G A B' y∈H.outside ∧ ρ (G A B' y)=Real.sqrt (A*B') ∧
        t (G A B' y)=(Real.log A-Real.log B')/(2*κ))
    (move:∀ s y A B',G A B' y∈H.outside→
        H.flow.eval s (G A B' y)=G (Real.exp (κ*s)*A) (Real.exp (-(κ*s))*B') (P.eval s y))
    (eqY:∀ a b y,Y ((a,b),toK y)=G a b y)
    (signed:∀ m:K,let I₂:=𝓘(ℝ,ℝ×ℝ)
      (∀ᶠ z:(ℝ×ℝ)×K in 𝓝 (0,m),∃E:OpenPartialHomeomorph ((ℝ×ℝ)×K) M,
        z∈E.source ∧ Y=ᶠ[𝓝 z]E ∧ ContMDiffAt (I₂.prod I₂) STModel ∞ Y z ∧
        ContMDiffAt STModel (I₂.prod I₂) ∞ E.symm (Y z)) ∧
      Y (0,m)=q m ∧
      (∀u v:ℝ×ℝ,(show SpaceTimeModel from mfderiv (I₂.prod I₂) STModel Y (0,m) (u,v))=
        u.1 • k m+u.2 • n m+(show SpaceTimeModel from mfderiv I₂ STModel q m v)) ∧
      H.g (q m) (k m) (k m)=0 ∧ H.g (q m) (n m) (n m)=0 ∧ H.g (q m) (k m) (n m)=1/2 ∧
      FutureCausal H.g H.timeDirection (q m) (k m) ∧ FutureCausal H.g H.timeDirection (q m) (-(n m)) ∧
      ∀v:ℝ×ℝ,let u:SpaceTimeModel:=mfderiv I₂ STModel q m v
        H.g (q m) (k m) u=0 ∧ H.g (q m) (n m) u=0 ∧ (v≠0→0<H.g (q m) u u))
    (cover:∀p:H.actualOutsideOpen,H.actualOrbitProjection p∈e.source→
      Real.exp (-(e (H.actualOrbitProjection p)).1)<η→
      ∃r s:ℝ,∃y:C,r=Real.exp (-(e (H.actualOrbitProjection p)).1)∧0<r∧r<η∧
        p.val=G (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) y) :
    ∃a≥C₀.start i,∃A:C30RTod5ActualDeepEndClock adm (C₀.above i a) (C₀.depth i),
      A.t=t ∧ A.ell=(fun p=> -Real.log (ρ p)):=by
  classical
  let I₂:=𝓘(ℝ,ℝ×ℝ)
  have yr(m:K):
      ∀ᶠ z:(ℝ×ℝ)×K in 𝓝 (0,m),0<z.1.1→0<z.1.2→
       t (Y z)=(Real.log z.1.1-Real.log z.1.2)/(2*κ) ∧ ρ (Y z)=Real.sqrt (z.1.1*z.1.2) := by
    have row₁:Continuous (fun z:(ℝ×ℝ)×K=>z.1.1):=continuous_fst.comp continuous_fst
    have row₂:Continuous (fun z:(ℝ×ℝ)×K=>z.1.2):=continuous_snd.comp continuous_fst
    have near₁:∀ᶠ z:(ℝ×ℝ)×K in 𝓝 (0,m),z.1.1<η:=
      row₁.continuousAt.eventually (Iio_mem_nhds ηp)
    have near₂:∀ᶠ z:(ℝ×ℝ)×K in 𝓝 (0,m),z.1.2<η:=
      row₂.continuousAt.eventually (Iio_mem_nhds ηp)
    filter_upwards [near₁,near₂] with z z₁ z₂ a d
    have prod:z.1.1*z.1.2<η^2:=by rw [pow_two];exact mul_lt_mul'' z₁ z₂ a.le d.le
    have small:Real.sqrt (z.1.1*z.1.2)<η:= (Real.sqrt_lt' ηp).2 prod
    obtain ⟨y,eq⟩:=onto z.2
    have actual:Y z=G z.1.1 z.1.2 y := by
      have res:=eqY z.1.1 z.1.2 y
      change Y ((z.1.1,z.1.2),toK y)=G z.1.1 z.1.2 y at res
      rw [eq] at res
      exact res
    rw [actual]
    exact ⟨(readAll _ _ a d small y).2.2,(readAll _ _ a d small y).2.1⟩
  have minimum(r:ℝ)(h:r∈Ioo (0:ℝ) η):Real.sqrt (r*r)=r:=by rw [←pow_two,Real.sqrt_sq h.1.le]
  have inOld:∀r∈Ioo (0:ℝ) η,∀y,G r r y∈H.outside:=by
    intro r h y
    have hr:Real.sqrt (r*r)<η:=(minimum r h).trans_lt h.2
    exact (readAll _ _ h.1 h.1 hr y).1
  have undo(s:ℝ)(y:C):P.eval s (P.eval (-s) y)=y:=by rw [←P.add,add_neg_cancel,P.zero]
  have sameFlow:∀s y r,r∈Ioo (0:ℝ) η→
      H.flow.eval s (G r r y)=G (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) (P.eval s y):=by
    intro s y r hr
    have q:=move s y r r (inOld r hr y)
    change H.flow.eval s (G r r y)=G (Real.exp (κ*s)*r) (Real.exp (-(κ*s))*r) (P.eval s y) at q
    rw [mul_comm (Real.exp (κ*s)) r,mul_comm (Real.exp (-(κ*s))) r] at q
    exact q
  have localPrice(y:C):∃ U:Set C,IsOpen U∧y∈U∧∃ v>0,∃ γ>0,∃ C>0,
      ∀z∈U,∀r∈Ioo (0:ℝ) v,C30RTod5ActualMixedDiagonalPrice H t ρ γ C (G r r z) := by
    let m:=toK y
    let Aq:((ℝ×ℝ)→L[ℝ]SpaceTimeModel):=mfderiv I₂ STModel q m
    obtain ⟨rooms,zero,jet,kk,nn,kn',fu,pa,orth⟩:=signed m
    have eq₀:Y (0,m)=q m:=zero
    have sym(u v:TVec (q m)):H.g (q m) u v=H.g (q m) v u:=
      c30rTod5_lorentz_metric_is_symmetric_at_an_original_event H (q m) u v
    obtain ⟨U,Uo,Ux,v,vp,j,jp,C,Cp,price⟩:=
      c30rTod5_an_actual_bismooth_signed_normal_product_supplies_true_balanced_diagonal_clock_prices_on_an_open_angular_neighbourhood
        H Y m t ρ κ κp rooms (yr m) (k m) (n m) Aq jet
          (by rw [eq₀];exact kk) (by rw [eq₀];exact nn) (by rw [eq₀,kn'];norm_num)
          (by rw [eq₀];exact fu) (by rw [eq₀];exact pa) (by
            intro v'
            rw [eq₀,sym (Aq v') (k m),sym (Aq v') (n m)]
            exact ⟨(orth v').1,(orth v').2.1⟩)
    have xU:y∈toK ⁻¹' U:=Ux
    refine ⟨toK ⁻¹' U,Uo.preimage cK,xU,v,vp,j,jp,C,Cp,?_⟩
    intro z hz r hr
    have a:=price (toK z) hz r hr
    have e0:Y ((r,r),toK z)=G r r z:=eqY r r z
    rw [e0] at a
    exact a
  exact c30rTod5_one_finite_cover_of_actual_balanced_angular_rooms_pays_one_complete_original_mixed_clock
      adm C₀ i e room depth t ρ G P.eval κ η ηp aff dep inOld undo sameFlow cover localPrice

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_fixed_actual_signed_wholly_attained_writer_pays_its_own_exterior_deep_clock_with_literal_readers
