import C30RTod6TheSameGenuineMovingChargedGraphAndItsOwnSpatialSlopeTransportAllNativeSpacetimeFieldPricesIntoTheActualConormalAndGramBook
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ

private theorem c30rTod6_local_matrix_slot_bound_NY (k:ℕ)(G:E→Mat)(x:E)(sm:ContDiffAt ℝ ∞ G x)(B:ℝ)(bp:0≤B)
    (bounds:∀i j:Ix4,‖iteratedFDeriv ℝ k (fun z=>G z i j) x‖≤B):
    ‖iteratedFDeriv ℝ k G x‖≤B:=by
  let row(i:Ix4):Mat→L[ℝ](Ix4→ℝ):=ContinuousLinearMap.proj i
  let col(j:Ix4):(Ix4→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj j
  apply (iteratedFDeriv ℝ k G x).opNorm_le_bound bp
  intro v
  apply (Matrix.norm_le_iff (mul_nonneg bp (Finset.prod_nonneg (fun i _=>norm_nonneg (v i))))).2
  intro i j
  have rd:=((col j).comp (row i)).iteratedFDeriv_comp_left sm (by simp : (k:ℕ∞ω)≤∞)
  have same:=congrArg (fun T:ContinuousMultilinearMap ℝ (fun _:Fin k=>E) ℝ=>T v) rd
  change iteratedFDeriv ℝ k (fun z=>G z i j) x v=iteratedFDeriv ℝ k G x v i j at same
  rw [←same]
  exact (iteratedFDeriv ℝ k (fun z=>G z i j) x).le_of_opNorm_le (bounds i j) v

/-- Both physical lapses use the same local estimate, with the original
metric and unit weight for the Jacobi section, and the sharp metric and
its actual Ernst power for the final section.  The cutoff is taken only
after fixing the jet order and the requested exponent. -/
theorem c30rTod6_each_measured_positive_lapse_on_a_genuine_charged_end_roof_has_all_true_spatial_jet_rates_on_the_same_physical_ball
 (p:V)(R η:ℝ)(Rp:0<R)(ηp:0<η)(O K:Set E)(oo:IsOpen O)(ko:K⊆O)
 (u:ℝ→V→ℝ)(G:ℝ→E→Mat)(T:ℝ→E→E)(a:ℝ→E→ℝ)(N:ℝ→V→ℝ)
 (D d m:ℝ)(D0:0≤D)(dp:0<d)(mp:0<m)
 (us:∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (u ε) (ball p R))
 (gs:∀ε∈Ioo (0:ℝ) η,∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G ε z i j) O)
 (ts:∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (T ε) O)
 (as₀:∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (a ε) O)
 (gP:∀n:ℕ,∀i j:Ix4,∃C≥0,∀ε∈Ioo (0:ℝ) η,∀y∈K,‖iteratedFDeriv ℝ n (fun z=>G ε z i j) y‖≤C)
 (tP:∀n:ℕ,∃C≥0,∀ε∈Ioo (0:ℝ) η,∀y∈K,‖iteratedFDeriv ℝ n (T ε) y‖≤C)
 (aP:∀n:ℕ,∃C≥0,∀ε∈Ioo (0:ℝ) η,∀y∈K,‖iteratedFDeriv ℝ n (a ε) y‖≤C)
 (jets:∀γ∈Ioo (0:ℝ) 1,∀n:ℕ,∃C≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀y∈ball p R,‖iteratedFDeriv ℝ n (u ε) y‖≤C*ε^γ):
 let z:=fun ε=>actualGraphTiltedRepackImmersion (u ε)
 let v:=fun ε x=>(actualGraphFullJetDisplay (u ε) x).2.2
 (∀ε∈Ioo (0:ℝ) η,MapsTo (z ε) (ball p R) K)→
 (∀ε∈Ioo (0:ℝ) η,∀x∈ball p R,let y:=z ε x;let P:=c30rTod5OwnMatrixConormalPressure (G ε y,v ε x)
    ‖(G ε y)⁻¹‖≤D ∧ (G ε y).det≤ -d ∧ m≤P ∧ |T ε y 0|≤ε ∧ 0<N ε x ∧
    P*(N ε x)^2=(a ε y*(T ε y 0-∑i:Ix3,v ε x i*T ε y i.succ))^2)→
 ∀s∈Ioo (0:ℝ) 1,∀n:ℕ,∃C≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p (R/2),
       ‖iteratedFDeriv ℝ n (N ε) x‖≤C*ε^s:=by
 classical
 intro z v maps reads
 have GM(ε:ℝ)(he:ε∈Ioo (0:ℝ) η):ContDiffOn ℝ ∞ (G ε) O:=
    contDiffOn_pi.mpr (fun i=>contDiffOn_pi.mpr (gs ε he i))
 have gb(n:ℕ):∃C≥0,∀ε∈Ioo (0:ℝ) η,∀y∈K,‖iteratedFDeriv ℝ n (G ε) y‖≤C:=by
   choose b bp hb using gP n
   let C:=∑i:Ix4,∑j:Ix4,b i j
   have le(i j:Ix4):b i j≤C:=(Finset.single_le_sum (fun t _=>bp i t) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun t _=>Finset.sum_nonneg (fun l _=>bp t l)) (Finset.mem_univ i))
   have cp:0≤C:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>bp i j))
   exact ⟨C,cp,fun ε he y hy=>c30rTod6_local_matrix_slot_bound_NY n (G ε) y ((GM ε he).contDiffAt (oo.mem_nhds (ko hy))) C cp
      (fun i j=>(hb i j ε he y hy).trans (le i j))⟩
 obtain ⟨cg,cgp,bg⟩:=gb 0
 obtain ⟨ct,ctp,bt⟩:=tP 0
 obtain ⟨ca,cap,ba⟩:=aP 0
 obtain ⟨c,cp,δ₁,d₁,hD⟩:=jets (1/2) (by constructor <;> norm_num) 1
 let δ:=min η (min 1 δ₁)
 have δp:0<δ:=lt_min ηp (lt_min zero_lt_one d₁)
 let J:=Ioo (0:ℝ) δ
 let pick(t:ℝ):J:=if h:t∈J then ⟨t,h⟩ else ⟨δ/2,half_pos δp,half_lt_self δp⟩
 let e:=fun t=>(pick t).val
 have he(t:ℝ):e t∈Ioo (0:ℝ) η:=⟨(pick t).property.1,(pick t).property.2.trans_le (min_le_left _ _)⟩
 have he1(t:ℝ):e t≤1:=(pick t).property.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
 have heD(t:ℝ):e t∈Ioo (0:ℝ) δ₁:=⟨(he t).1,(pick t).property.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
 have late(b:ℝ)(h:0<b):∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo 0 b:=inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h))
 have eq:∀ᶠ t:ℝ in 𝓝[>] 0,e t=t:=(late δ δp).mono fun t ht=>by
   have ok:t∈J:=ht
   simp only [e,pick,dif_pos ok]
 have rj(S:Set V)(Sc:IsCompact S)(SU:S⊆ball p R):C30RTod6EachActualSpatialJetIsEventuallyBoundedOn (𝓝[>] (0:ℝ)) (fun t=>u (e t)) S:=by
   intro j
   obtain ⟨b,bp,θ,θp,h⟩:=jets (1/2) (by constructor <;> norm_num) j
   refine ⟨b,bp,?_⟩
   filter_upwards [eq,late θ θp,late 1 zero_lt_one] with t eqT ht h₁ x hx
   rw [eqT];exact (h t ht x (SU hx)).trans (mul_le_of_le_one_right bp (Real.rpow_le_one h₁.1.le h₁.2.le (by norm_num)))
 have pack:=c30rTod6_the_actual_Killing_conormal_book_of_a_moving_charged_end_graph_has_all_its_uniform_spatial_jets_from_the_ambient_fields_and_the_same_roof
    (𝓝[>] (0:ℝ)) (fun t=>u (e t)) (fun t=>G (e t)) (fun t=>T (e t)) (fun t=>a (e t)) (ball p R) O K isOpen_ball oo ko
    (fun t=>us _ (he t)) (fun t=>GM _ (he t)) (fun t=>ts _ (he t)) (fun t=>as₀ _ (he t)) (fun t=>maps _ (he t)) rj
    (fun n=>by obtain ⟨b,bp,h⟩:=gb n;exact ⟨b,bp,Eventually.of_forall (fun t=>h _ (he t))⟩)
    (fun n=>by obtain ⟨b,bp,h⟩:=tP n;exact ⟨b,bp,Eventually.of_forall (fun t=>h _ (he t))⟩)
    (fun n=>by obtain ⟨b,bp,h⟩:=aP n;exact ⟨b,bp,Eventually.of_forall (fun t=>h _ (he t))⟩)
 let C₀:=D+cg+ct+ca+‖actualGraphWrittenDualCLM‖*c
 have C₀p:0≤C₀:=by dsimp only [C₀];positivity
 let book:=fun t x=>((G (e t) (z (e t) x),v (e t) x),(T (e t) (z (e t) x),a (e t) (z (e t) x)))
 have size(t:ℝ)(x:V)(hx:x∈ball p R):‖v (e t) x‖≤‖actualGraphWrittenDualCLM‖*c:=by
   have dx:‖fderiv ℝ (u (e t)) x‖≤c*(e t)^(1/2:ℝ):=by simpa only [norm_iteratedFDeriv_one] using hD _ (heD t) x hx
   exact (actualGraphWrittenDualCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (dx.trans (mul_le_of_le_one_right cp (Real.rpow_le_one (he t).1.le (he1 t) (by norm_num)))) (norm_nonneg _))
 intro s hs n
 let γ:=(1+s)/2
 have sg:s<γ:=by dsimp [γ];linarith only [hs.2]
 have hg:γ∈Ioo (0:ℝ) 1:=by dsimp [γ];constructor <;> linarith only [hs.1,hs.2]
 obtain ⟨B,Bp,ε₀,εp,first⟩:=jets γ hg 1
 obtain ⟨C,hC,h⟩:=c30rTod6_the_true_physical_conormal_of_a_charged_graph_delivers_every_strict_subcritical_spatial_lapse_jet_without_division_by_a_vanishing_normal_read
   (𝓝[>] (0:ℝ)) id book (fun t=>N (e t)) p (R/2) R γ s (half_pos Rp) (half_lt_self Rp) sg C₀ d m C₀p dp mp pack.1
   (fun t x hx=>by
      let zz:=z (e t) x
      have zk:=maps (e t) (he t) hx
      obtain ⟨inv,det,press,_,_,_⟩:=reads (e t) (he t) x hx
      have g₀:‖G (e t) zz‖≤cg:=by simpa only [norm_iteratedFDeriv_zero] using bg _ (he t) zz zk
      have t₀:‖T (e t) zz‖≤ct:=by simpa only [norm_iteratedFDeriv_zero] using bt _ (he t) zz zk
      have a₀:|a (e t) zz|≤ca:=by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using ba _ (he t) zz zk
      have v0:=size t x hx
      dsimp only [book];refine ⟨g₀.trans ?_,inv.trans ?_,v0.trans ?_,det,press,t₀.trans ?_,a₀.trans ?_⟩ <;> dsimp only [C₀] <;> linarith only [D0,cgp,ctp,cap,mul_nonneg (norm_nonneg actualGraphWrittenDualCLM) cp])
   (fun t x hx=>(reads (e t) (he t) x hx).2.2.2.2)
   ((late 1 zero_lt_one).mono fun _ h=>⟨h.1,h.2.le⟩) (by
     refine ⟨max 1 B,le_max_of_le_left zero_le_one,?_⟩
     filter_upwards [eq,late ε₀ εp] with t ht hε x hx
     obtain ⟨_,_,_,clk,_,_⟩:=reads (e t) (he t) x hx
     change |T (e t) (z (e t) x) 0|≤_ ∧ ∀i,|v (e t) x i|≤_
     have et:0<e t:=(he t).1
     have vpow:0≤t^γ:=Real.rpow_nonneg hε.1.le _
     constructor
     · have gain:e t≤(e t)^γ:=by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_ge et (he1 t) hg.2.le)
       calc _≤e t:=clk
            _≤(e t)^γ:=gain
            _≤_:=by rw [ht];simpa only [one_mul,id_eq] using mul_le_mul_of_nonneg_right (le_max_left 1 B) vpow
     · intro i
       rw [ht];change |(actualGraphFullJetDisplay (u t) x).2.2 i|≤_
       rw [actualGraph_same_regraph_actual_slope_in_Appendix_axis]
       have df:‖fderiv ℝ (u t) x‖≤B*t^γ:=by simpa only [norm_iteratedFDeriv_one] using first t hε x hx
       have q:‖fderiv ℝ (u t) x (endUnitAxis i)‖≤‖fderiv ℝ (u t) x‖:=by simpa only [horizon_appendix_endUnitAxis_norm,mul_one] using (fderiv ℝ (u t) x).le_opNorm (endUnitAxis i)
       exact (show |fderiv ℝ (u t) x (endUnitAxis i)|≤_ from q).trans (df.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) vpow))) pack.2 n
 have due:∀ᶠ t:ℝ in 𝓝[>] 0,∀x∈closedBall p (R/2),‖iteratedFDeriv ℝ n (N t) x‖≤C*t^s:=by
   filter_upwards [eq,h] with t et pay
   simpa only [et,id_eq] using pay
 obtain ⟨δ',pos,inside⟩:=Metric.mem_nhdsWithin_iff.mp due
 exact ⟨C,hC,δ',pos,fun ε he=>inside ⟨mem_ball.mpr (by simpa only [Real.dist_eq,sub_zero,abs_of_pos he.1] using he.2),he.1⟩⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_each_measured_positive_lapse_on_a_genuine_charged_end_roof_has_all_true_spatial_jet_rates_on_the_same_physical_ball
