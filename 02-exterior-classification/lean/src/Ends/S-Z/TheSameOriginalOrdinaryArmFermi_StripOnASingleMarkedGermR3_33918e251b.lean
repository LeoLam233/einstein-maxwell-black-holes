import C30RSeatEndsEveryOriginalFiniteOrdinaryArmInThePartlyMissingComponentCarriesAnExhaustiveCutOfTheActualDegreeOneSectionInTheSameMaterialLogarithmicLayerAtItsActualOriginalAngleR3
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput WedgeEdge
noncomputable section
variable {M S B C:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace B][TopologicalSpace C]
local notation "Ω" => (ℝ×ℝ)

private theorem compact_time_of_a_single_physical_reader {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
 (K:Set X)(kc:IsCompact K)(y:Y)(P:X×Y→Prop)
 (near:∀s∈K,∀ᶠ z:X×Y in 𝓝 (s,y),P z):∀ᶠ u:Y in 𝓝 y,∀s∈K,P (s,u):=by
 let A:Set (X×Y):={z|P z}
 have sub:K×ˢ({y}:Set Y)⊆interior A:=by
   rintro ⟨s,z⟩ ⟨hs,hz⟩;change z=y at hz;subst z;exact mem_interior_iff_mem_nhds.mpr (near s hs)
 obtain ⟨U,V,_,vo,uk,vy,all⟩:=generalized_tube_lemma kc isCompact_singleton isOpen_interior sub
 filter_upwards [vo.mem_nhds (vy (mem_singleton y))] with u hu
 intro s hs;exact interior_subset (all ⟨uk hs,hu⟩)

/-- The measured clock here is the original stationary time, not a
stationary extrapolation of a chosen cut.  Reversal on the past arm
changes its time sign and swaps its two normal columns, but does not
alter the one physical Fermi reader. -/
theorem the_balanced_spacetime_orbit_has_the_actual_two_opposite_exponential_fermi_columns_uniformly_on_each_bounded_strip_at_every_original_ordinary_arm_label
 (H:ClassificationInput (M:=M) (S:=S))(F:StationaryFlow B)(f:Ω×B→M)(ρ:B→ℝ)(cr:Continuous ρ)(pr:∀y,0<ρ y)
 (ι:C→B)(ic:Continuous ι)(up:Bool)(i:C)(v:C→ℝ)(vp:∀y,0<v y)(Ψ:Ω×C→M)
 (written:∀ᶠ z:Ω×C in 𝓝 (0,i),0<z.1.1→0<z.1.2→f (z.1,ι z.2)=Ψ (actualOrientedArmNormalPair up v z))
 (κ T d:ℝ)(kp:0<κ)(dp:0<d)(fixed:∀y,F.eval T y=y):
 let G:=fun z:Ω×B=>f (trueNormalFibreMove (ρ z.2) z.1,z.2)
 (∀n∈truePositiveNormalSquare d,∀y:B,let r:=Real.sqrt (n.1*n.2);let t:=Real.log (n.1/r)/κ
     0<r ∧ r<d ∧ G (n,y)=H.flow.eval t (G ((r,r),F.eval (-t) y)))→
 let k:=fun y:C=>v y*ρ (ι y)
 let A:=fun y=>if up then k y else (k y)⁻¹
 let B' :=fun y=>if up then (k y)⁻¹ else k y
 let orbit:=fun (r:ℝ)(y:C)(s:ℝ)=>H.flow.eval (orientedStationaryTime up s/κ) (G ((r,r),F.eval (-(orientedStationaryTime up s/κ)) (ι y)))
 (∀r y s,orbit r y (s+κ*T)=H.flow.eval (orientedStationaryTime up T) (orbit r y s)) ∧
 ∀K:Set ℝ,IsCompact K→∀ᶠ z:ℝ×C in 𝓝 (0,i),0<z.1→∀s∈K,
     orbit z.1 z.2 s=Ψ ((z.1*(A z.2*Real.exp s),z.1*(B' z.2*Real.exp (-s))),z.2):=by
 intro G each k A B' orbit
 have os:Continuous (orientedStationaryTime up):=by
   cases up
   · exact continuous_id.neg
   · exact continuous_id
 constructor
 · intro r y s
   have shift:orientedStationaryTime up (s+κ*T)/κ=orientedStationaryTime up s/κ+orientedStationaryTime up T:=by
     cases up <;> simp only [orientedStationaryTime,Bool.false_eq_true,if_false,if_true] <;> field_simp [kp.ne'] <;> ring
   have idneg(y:B):F.eval (-(orientedStationaryTime up T)) y=y:=by
     cases up
     · simpa only [orientedStationaryTime,Bool.false_eq_true,if_false,neg_neg] using fixed y
     · change F.eval (-T) y=y
       calc
         F.eval (-T) y=F.eval (-T) (F.eval T y):=congrArg (F.eval (-T)) (fixed y).symm
         _=y:=by rw [← F.add,neg_add_cancel,F.zero]
   dsimp only [orbit];rw [shift,neg_add,F.add,idneg,add_comm (orientedStationaryTime up s/κ) _,H.flow.add]
 · intro K kc
   let Q:=fun z:ℝ×(ℝ×C)=>0<z.2.1→ orbit z.2.1 z.2.2 z.1=Ψ ((z.2.1*(A z.2.2*Real.exp z.1),z.2.1*(B' z.2.2*Real.exp (-z.1))),z.2.2)
   have single:∀s∈K,∀ᶠ z:ℝ×(ℝ×C) in 𝓝 (s,(0,i)),Q z:=by
     intro s _
     let u:ℝ×(ℝ×C):=(s,(0,i))
     let X:=fun z:ℝ×(ℝ×C)=>z.2.1*Real.exp (orientedStationaryTime up z.1)
     let Y:=fun z:ℝ×(ℝ×C)=>z.2.1*Real.exp (-(orientedStationaryTime up z.1))
     let p:=fun z:ℝ×(ℝ×C)=>ρ (ι z.2.2)
     have xc:Continuous X:=continuous_snd.fst.mul (Real.continuous_exp.comp (os.comp continuous_fst))
     have yc:Continuous Y:=continuous_snd.fst.mul (Real.continuous_exp.comp (os.comp continuous_fst).neg)
     have pc:Continuous p:=cr.comp (ic.comp continuous_snd.snd)
     let N:=fun z:ℝ×(ℝ×C)=>((p z*X z,Y z/p z),z.2.2)
     have nc:Continuous N:=((pc.mul xc).prodMk (yc.div pc (fun _=>(pr _).ne'))).prodMk continuous_snd.snd
     have x0:X u=0:=by simp [X,u]
     have y0:Y u=0:=by simp [Y,u]
     have n0:N u=((0:Ω),i):=by simp [N,x0,y0,u,X,Y]
     have tend:Tendsto N (𝓝 u) (𝓝 ((0:Ω),i)):=n0 ▸ nc.tendsto u
     have xd:∀ᶠ z in 𝓝 u,X z<d:=xc.continuousAt.eventually (Iio_mem_nhds (x0.symm ▸ dp))
     have yd:∀ᶠ z in 𝓝 u,Y z<d:=yc.continuousAt.eventually (Iio_mem_nhds (y0.symm ▸ dp))
     filter_upwards [tend.eventually written,xd,yd] with z val hxd hyd
     intro rp
     let r:=z.2.1;let y:=z.2.2;let τ:=orientedStationaryTime up z.1
     have xP:0<X z:=mul_pos rp (Real.exp_pos _)
     have yP:0<Y z:=mul_pos rp (Real.exp_pos _)
     have pos:(X z,Y z)∈truePositiveNormalSquare d:=⟨⟨xP,hxd⟩,yP,hyd⟩
     have prod:X z*Y z=r^2:=by change (r*Real.exp τ)*(r*Real.exp (-τ))=_;rw [Real.exp_neg];field_simp
     have ratio:X z/r=Real.exp τ:=by change r*Real.exp τ/r=_;apply (div_eq_iff (show r≠0 from rp.ne')).mpr;ring
     have eq:=(each (X z,Y z) pos (ι y)).2.2
     change G ((X z,Y z),ι y)=H.flow.eval (Real.log (X z/Real.sqrt (X z*Y z))/κ) (G ((Real.sqrt (X z*Y z),Real.sqrt (X z*Y z)),F.eval (-(Real.log (X z/Real.sqrt (X z*Y z))/κ)) (ι y))) at eq
     rw [prod,Real.sqrt_sq rp.le,ratio,Real.log_exp] at eq
     have hphys:=val (mul_pos (pr (ι y)) xP) (div_pos yP (pr (ι y)))
     have pair:actualOrientedArmNormalPair up v (N z)=((r*(A y*Real.exp z.1),r*(B' y*Real.exp (-z.1))),y):=by
       cases up <;> simp only [actualOrientedArmNormalPair,orientedStationaryTime,N,p,X,Y,r,y,A,B',k,Bool.false_eq_true,if_false,if_true,neg_neg,div_eq_mul_inv,mul_inv_rev] <;> congr 2 <;> ring
     exact eq.symm.trans (hphys.trans (congrArg Ψ pair))
   filter_upwards [compact_time_of_a_single_physical_reader K kc ((0:ℝ),i) Q single] with z ok
   intro rp s hs;exact ok s hs rp
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_balanced_spacetime_orbit_has_the_actual_two_opposite_exponential_fermi_columns_uniformly_on_each_bounded_strip_at_every_original_ordinary_arm_label
