# Theorem correspondence

Numbering follows [arXiv v3](https://arxiv.org/pdf/2508.15598v3). All main results are open.

| Result | Target | Status |
| --- | --- | --- |
| 1.1 and 3.5 | Invariance viewed from a shock | Open |
| 1.2 | Recentered open-system limit | Open |
| 1.3 | Classification of extremal invariant laws | Open |
| 1.4(i) | Shock-frame fluctuations | Open |
| 1.4(ii) | Deterministic initial slopes | Open |
| 1.4(iii) | Jointly invariant fluctuations | Open |

## Dependencies

* [StationaryHorizon.Main](Horizon/StationaryHorizon/Main.lean) proves joint invariance and attraction with the directed landscape and horizon law hypotheses. Its upper semicontinuous initial data have a linear upper bound. Applying it to prescribed finite slopes requires a conversion. General fixed point profiles require a separate argument.
* [StationaryHorizon.ExitOrder](Horizon/StationaryHorizon/ExitOrder.lean) supplies comparison at ordered maximizing exits. For Proposition 4.4 the proposed argument compares an eternal solution with two rational Busemann directions and then takes limits in the slopes.
* The intended proof of 1.4(iii) uses Proposition 4.6 and Lemmas 5.1 and 5.4. The height difference is also needed for the V-shaped exclusion in Section 4.
* The other branches require Brownian path decomposition, reversal and drifted Bessel estimates, the meander limit for 1.2, and asymptotic independence with the GOE law for 1.4(ii). The candidate Airy mixing argument still needs both mixing and the supremum law.

## Checks for the Brownian calculations

Before using (3.38)–(3.39), check the Rayleigh transform by integration by parts. The boundary term is 1 and the remaining Gaussian integral carries the factor $a e^{a^2/2}$. For (D.7), check normalization on the constant observable 1 and divide the weighted expectation by the total weight. These checks are pending formal proofs.
